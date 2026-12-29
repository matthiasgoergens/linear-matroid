"""Reduced-cap audit of splitting and rejoining whole blocks.
Greedy scans stand in for batched calls. No comparison timing."""
from collections import Counter
from functools import cache
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_minor_walk import divide

rng = Random(319)
stats = Counter()


def check(rank, n, q):
    E = frozenset(range(n))
    order = rng.sample(sorted(E), n)
    B = frozenset(scan(rank, set(), rng.sample(order, n)))
    X = E-B
    dual = lambda s: len(s) + rank(E-s) - len(B)

    @cache
    def free(P):
        return frozenset(scan(rank, B-P, [i for i in order if i in P]))

    @cache
    def data(P):
        low = free(P | X)
        anti = scan(dual, X-P, [i for i in reversed(order) if i in P | B])
        lo, hi = low & P, P-anti
        one = free((P & B) | (X-P))
        two = scan(dual, X-P, [i for i in reversed(order) if i in (P & X) | (B-P)])
        s = len(one-P) + len(two-P)
        assert lo <= free(P) <= hi and len(hi-lo) <= s
        return lo, hi, low, anti, s

    split = {}
    def make(P):
        if len(P) > 1:
            Q = frozenset(sorted(P)[:len(P)//2])
            split[P] = frozenset([Q, P-Q])
            make(Q)
            make(P-Q)
    make(E)
    states = [frozenset(frozenset([i]) for i in E)]
    parents = {}
    for v in range(1, q+1):
        j = v-1 if rng.random() < .65 else rng.randrange(v)
        p = states[j]
        P = rng.choice([x for x, cs in split.items() if x in p or cs <= p])
        states.append(p ^ split[P] ^ {P})
        parents[v] = j

    ans = [frozenset().union(*(free(a) for a in p)) for p in states]
    # Query every union of the blocks in one intermediate state.
    # A different anchor, grouping everything together, supplies the predictions.
    parts = sorted(min(states, key=lambda z: abs(len(z)-6)), key=min)
    for mask in range(1 << len(parts)):
        V = frozenset().union(*(a for j, a in enumerate(parts) if mask >> j & 1))
        fixed, pending = set(), set()
        for a in parts:
            if a <= V:
                l, h, f, g, _ = data(a)
                assert len(f ^ (free(E) & a)) + len(g ^ (a-free(E))) == 2*len(h-l)
                fixed.update(l)
                pending.update(h-l)
        assert fixed | scan(rank, (B-V) | fixed,
                            [i for i in order if i in pending]) == free(V)
        stats['unions'] += 1
    pos, who, centres, up = [0], [0], {}, {}
    for v, j in parents.items():
        diff = states[j] ^ states[v]
        diff = diff - {max(diff, key=len)}
        w = 1 + sum(data(a)[-1] for a in diff)
        prev = pos[j]
        for i in range(2*w+1):
            x = len(who)
            up[x] = prev
            if i == w:
                centres[x] = w
            who.append(j if i < w else v)
            prev = x
        pos.append(prev)

    known = {0}
    def tree(S):
        e = rng.choice(sorted(S))
        if len(ans[who[e]]-B) <= int(len(S)**.25):
            known.add(e)
        if len(S) == 1:
            return S, []
        return S, [tree(A) for A in divide(S, up)]

    def fill(S, anchor):
        ref = ans[who[anchor]]
        vertices = {who[x] for x in S | {up[x] for x in S}}
        parts = frozenset().union(*(states[v] for v in vertices))
        atoms = {a for a in parts if not any(b < a for b in parts)}
        weight = [centres[e] for e in S if e in centres]
        assert len(weight) <= 1 or sum(weight) <= len(S)
        common = frozenset.intersection(*(states[v] for v in vertices))
        pending, fixed = set(), set()
        for a in atoms:
            if a in common:
                fixed.update(ref & a)
                continue
            l, h, f, g, _ = data(a)
            assert l <= ref & a <= h
            assert len(f ^ (ref & a)) + len(g ^ (a-ref)) == 2*len(h-l)
            pending.update(h-l)
            fixed.update(l)
        assert len(pending) <= sum(weight)
        stats['multi'] += len(weight) > 1
        stats['positive'] += bool(pending)
        stats['interpolated'] += len(S)
        for v in vertices:
            got = set(fixed)
            for a in states[v]:
                got.update(scan(rank, (B-a) | (a & fixed),
                                [i for i in order if i in a & pending]))
            assert got == ans[v]

    def visit(node, anchor):
        S, children = node
        good = [s & known for s, _ in children]
        if children and all(good):
            for child, anchors in zip(children, good):
                visit(child, min(anchors))
        else:
            fill(S, anchor)
    visit(tree(set(up)), 0)
    stats['transitions'] += q


if __name__ == '__main__':
    for _ in range(90):
        cols = [rng.randrange(64) for _ in range(12)]
        check(lambda s: len(greedy(cols, (), s)), 12, 24)
        check(vamos, 8, 24)
    assert stats['multi'] and stats['positive']
    print(stats)
