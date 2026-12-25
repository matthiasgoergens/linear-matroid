"""Stress-test TREE_PRICES.md pack rounding and path charges.

Numbers are true priority positions. Use small J to force rounding.
The exponential forecast phase is outside the scope of this test.
"""
from collections import Counter
from heapq import heapify, heappop, heappush
from random import Random

rng = Random(71293)


def tree(n, shape):
    keys = list(range(n))
    rng.shuffle(keys)
    if n == 1:
        return keys[0]
    if shape == 'star':
        return tuple(keys)
    if shape == 'comb':
        t = keys.pop()
        for x in keys:
            t = (x, t)
        return t
    while len(keys) > 1:
        k = rng.randint(2, min(8, len(keys)))
        children = []
        for _ in range(k):
            i = rng.randrange(len(keys))
            keys[i], keys[-1] = keys[-1], keys[i]
            children.append(keys.pop())
        keys.append(tuple(children))
    return keys[0]


def check(n, shape, J, shifted=False):
    # Nodes are indexed in postorder.
    nodes, leaves, parent = [], [], {}

    def visit(t):
        kids = [] if isinstance(t, int) else [visit(c) for c in t]
        v = len(nodes)
        nodes.append(kids)
        leaves.append(set().union(*(leaves[c] for c in kids)) if kids else {t})
        for c in kids:
            parent[c] = v
        return v

    root = visit(tree(n, shape))
    scale = [len(s).bit_length()-1 for s in leaves]
    wins = {x for x in range(n) if rng.random() < .7*(1-x/n)**4}
    marks = {v for v in parent if rng.random() < .3} | {root}
    first, target = {}, {}
    price = [max(s & wins, default=-1) for s in leaves]
    for v in reversed(range(root+1)):
        first[v] = v if v in marks else first[parent[v]]
        if not nodes[v]:
            x, = leaves[v]
            if price[first[v]] < x:
                target[x] = first[v]

    # Shift the origin of the capacity schedule (PRICE_BUDGET.md).
    L = 2**J
    def cap(j):
        if shifted:
            return 1 if j < J else 2**(1 + (j-J)//2)
        return 1 if j < J else 2**j

    bad, summary = set(), {}
    inputs, work, hits = Counter(), Counter(), Counter()

    def combine(packs, q, cut, rep):
        out = []
        for pack in sorted(packs, key=rep):
            if not out or len(out[-1][0])+len(pack) > q:
                out.append((set(), []))
            out[-1][0].update(pack)
            out[-1][1].append(rep(pack))
        crossed = [s for s, r in out if min(r) <= cut < max(r)]
        assert len(crossed) <= 1
        if crossed:
            hits['rounds'] += 1
            if shifted:
                wrong = {x for x in crossed[0] if (x <= cut) == (rep is max)}
                assert len(wrong) < q
                bad.update(wrong)
            else:
                bad.update(crossed[0])
        assert all(len(s) <= q for s, _ in out)
        return [s for s, _ in out]

    for v, kids in enumerate(nodes):
        if not kids:
            summary[v] = ([leaves[v]], [leaves[v]])
            continue
        if v != root and scale[v] == scale[parent[v]]:
            continue
        path, groups = [], []
        u = v
        while u is not None:
            path.append(u)
            nxt = None
            for c in nodes[u]:
                if scale[c] == scale[u]:
                    assert nxt is None
                    nxt = c
                else:
                    groups.append(c)
            u = nxt
        p = {g: price[first[parent[g]]] for g in groups}
        assert list(p.values()) == sorted(p.values(), reverse=True)
        home, a, d = {}, {}, {}
        for g in groups:
            if shifted and scale[v] >= J:
                band = 0 if scale[g] < J else 1 + (scale[g]-J)//2
                inputs[band] += len(leaves[g])
            elif not shifted:
                inputs[scale[g]//2] += len(leaves[g])
            hi, lo = summary[g]
            for s in hi:
                for x in s:
                    home[x], a[x] = g, max(s)
            for s in lo:
                for x in s:
                    d[x] = min(s)
        assert set(home) == leaves[v] == set(d)
        for y in leaves[v] - bad:
            if target.get(y) in path:
                for b in (wins & leaves[target[y]]) - bad:
                    hits['pairs'] += 1
                    assert b <= a[b] <= p[home[b]] <= p[home[y]] < d[y] <= y

        export = {target[x] for x in leaves[v] & target.keys()
                  if target[x] > v}
        assert len(export) <= 1
        cut = price[next(iter(export))] if export else -1
        heap = [(len(leaves[g]), g, leaves[g], *summary[g]) for g in groups]
        heapify(heap)
        serial = root
        while len(heap) > 1:
            _, _, s, h, l = heappop(heap)
            _, _, t, hh, ll = heappop(heap)
            s = s | t
            j = (len(s).bit_length()-1) // (1 if shifted else 2)
            if shifted:
                hits['budget'] += 2*(cap(j)-1)
            work[j] += len(s)
            high = combine(h+hh, cap(j), max(s & wins, default=-1), max)
            low = combine(l+ll, cap(j), cut, min)
            serial += 1
            heappush(heap, (len(s), serial, s, high, low))
        summary[v] = heap[0][-2:]
    assert all(x <= 2*n for x in inputs.values())
    assert all(x <= 24*n for x in work.values())
    if shifted:
        assert max(work.values(), default=0) <= 4*n
        assert inputs[0] <= n
        assert len(bad) <= hits['budget']
        assert hits['budget']*L <= 32*n
    return hits


if __name__ == '__main__':
    totals = Counter()
    for shape in ['star', 'comb', 'mixed']:
        for _ in range(200):
            totals.update(check(rng.randrange(2, 256), shape, rng.randrange(3)))
    assert min(totals['rounds'], totals['pairs']) > 0
    print('600 trees passed', dict(totals))

    shifted = Counter()
    for shape in ['star', 'comb', 'mixed']:
        for _ in range(200):
            shifted.update(check(rng.randrange(2, 256), shape, rng.randrange(1, 8), True))
    assert min(shifted['rounds'], shifted['pairs']) > 0
    print('600 shifted trees passed', dict(shifted))
