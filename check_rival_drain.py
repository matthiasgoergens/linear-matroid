"""Small binary checks for RIVAL_DRAIN. Stand in for batched extrema by sorting."""
from itertools import permutations, product
from random import Random
from functools import lru_cache
from check_depth_scan import scan

rng = Random(417)


def peel(B, E, allowed, pos, k):
    active, known = E.copy(), set()
    while active:
        light = set()
        for v in active:
            rowside = v in B
            pairs = [(v, u) if rowside else (u, v) for u in active]
            hits = [p for p in pairs if p in allowed and pos[p[1]] < pos[p[0]]]
            if len(hits) <= 4*k:
                light.add(v)
                known.update(hits)
        if 2*len(light) < len(active):
            return None
        active -= light
    return known


def test(cols, order, groups, cap):
    n = len(cols)
    E = set(order)
    pos = dict(zip(order, range(n)))
    group = {x: i for i, g in enumerate(groups) for x in g}

    @lru_cache(None)
    def rank(S):
        pivots = {}
        for j in S:
            v = cols[j]
            while v and v.bit_length() in pivots:
                v ^= pivots[v.bit_length()]
            if v:
                pivots[v.bit_length()] = v
        return len(pivots)

    def greedy(seq):
        S = frozenset()
        for x in seq:
            if rank(S | {x}) > len(S):
                S |= {x}
        return S

    G, B = greedy(order), greedy(range(n))
    edges = {(b,x) for b in B for x in E-B if group[b] != group[x]
             and rank((B-{b}) | {x}) == len(B)}
    bad = {(b,x) for b,x in edges if pos[x] < pos[b]}

    def width(seq, graph):
        i = {g: j for j, g in enumerate(seq)}
        if any(i[group[b]] > i[group[x]] for b,x in edges):
            return n+1
        w = 0
        for j in range(1, len(seq)):
            cut = [(b,x) for b,x in graph if i[group[b]] < j <= i[group[x]]]
            masks = {0}
            for b,x in cut:
                p = (1 << b) | (1 << x)
                masks |= {m | p for m in masks if m & p == 0}
            w = max(w, max(m.bit_count()//2 for m in masks))
            A = frozenset(x for g in seq[:j] for x in groups[g])
            assert rank(A) == len(A & B)
            assert rank(A)-len(A & G) <= w
        return w

    for k in range(n+1):
        known = peel(B, E, edges, pos, k)
        if known is not None:
            assert known == bad
            w, seq = min((width(s, known), s) for s in permutations(range(len(groups))))
            if w <= k:
                break
        else:
            assert all(width(s, bad) > k for s in permutations(range(len(groups))))
    assert w == k
    layout, e = [], 0
    for g in seq:
        hard = sorted(groups[g], key=pos.get)
        seen = set()
        for t, x in enumerate(hard, 1):
            batch = {x} - seen
            spare = list(set(hard) - seen - batch)
            batch.update(rng.sample(spare, rng.randint(0, min(len(spare), t+cap-len(seen)-len(batch)))))
            seen |= batch
            e = max(e, len(seen)-t)
            layout.extend(rng.sample(sorted(batch), len(batch)))
    def mapped(S):
        return rank(frozenset(layout[i] for i in S))
    for j in range(n+1):
        assert mapped(range(j))-len(G.intersection(layout[:j])) <= 2*k+e
    if 2*k+e > 4:  # avoid exponential simulation at high budgets
        return
    log, overflow = scan(n, mapped, lambda i: pos[layout[i]], 2*k+e)
    assert not overflow
    assert E - {layout[i] for i in log if i is not None} == G


if __name__ == '__main__':
    for cols in product(range(4), repeat=4):
        for order in permutations(range(4)):
            test(cols, order, [[0], [1,2], [3]], 1)
    for _ in range(800):
        n = rng.randrange(5, 24)
        cuts = [0] + sorted(rng.sample(range(1,n), rng.randrange(1, min(n,6)))) + [n]
        groups = [list(range(a,b)) for a,b in zip(cuts,cuts[1:])]
        test([rng.randrange(1 << (n//2)) for _ in range(n)],
             rng.sample(range(n), n), groups, rng.randrange(4))
    print('6144 exhaustive cases and 800 random cases passed')
