"""Check opposite forced triggers and search for one-sided Hall failures."""
from itertools import combinations
from random import Random


def check(vec, t, p, pred, example=False):
    labels = set(t)

    def span(items):
        vals = {0}
        for u in items:
            vals |= {v ^ vec[u] for v in vals}
        return vals

    def basis(order):
        return {u for i, u in enumerate(order) if vec[u] not in span(order[:i])}

    def cell(order, winners):
        z = [s.copy() for s in pred]
        for u in order:
            if u not in winners:
                z[u] |= {b for b in winners if vec[u] not in span(winners - {b})}
            for v in z[u].copy():
                z[u] |= z[v]
        return z

    def exchanges(order):
        pairs = set()
        for mask in range(1 << len(t)):
            s = {i for i in t if mask >> i & 1}
            if any(not order[i] <= s for i in s):
                continue
            v = span(s)
            front = [i for i in labels - s if order[i] <= s and vec[i] not in v]
            for i, j in combinations(front, 2):
                if vec[i] ^ vec[j] in v:
                    pairs.update([(i, j), (j, i)])
        return pairs

    g, h = basis(t), basis(p)
    a, b = cell(t, g), cell(p, h)
    common = [u & v for u, v in zip(a, b)]
    possible = exchanges(common)
    opposite = {(y, x) for y in g - h for x in h
                if y in a[x] and x in b[y] and (y, x) in possible}
    if example:
        assert g == {0, 1, 4} and h == {2, 3, 5}
        assert {x for y, x in opposite if y in {0, 1}} == {3}

    hits = {}
    for y in g - h:
        prefix = {i for i in labels - {y} if y not in a[i]}
        assert vec[y] not in span(prefix)
        for x in p:
            if x in b[y]:
                prefix.add(x)
                if vec[y] in span(prefix):
                    assert (y, x) in opposite
                    assert all(z not in common[y] and y not in common[z]
                               for z in hits.get(x, []))
                    hits.setdefault(x, []).append(y)
                    break
        else:
            raise AssertionError('no trigger')

    # Experimental only. Require the inversion in p instead of all
    # second-cell orders. Test Hall by enumerating the target sets.
    edges = exchanges(pred)
    for k in range(1, len(g - h) + 1):
        for s in combinations(g - h, k):
            neighbours = {x for y in s for x in h if (y, x) in edges and
                          y in a[x] and p.index(x) < p.index(y)}
            if len(neighbours) < k:
                raise AssertionError((vec, t, p, pred, s, neighbours))


if __name__ == '__main__':
    check([1, 2, 4, 5, 6, 7], [0, 1, 4, 5, 2, 3], [5, 3, 2, 0, 4, 1],
          [set() for _ in range(6)], True)
    rng = Random(42)
    for _ in range(3000):
        n = rng.randrange(4, 10)
        t = rng.sample(range(n), n)
        p = rng.sample(range(n), n)
        vec = rng.choices(range(1 << rng.randrange(1, 7)), k=n)
        pred = [set() for _ in t]
        rate = rng.random()
        for i, u in enumerate(t):
            for v in t[:i]:
                if p.index(v) < p.index(u) and rng.random() < rate:
                    pred[u] |= pred[v] | {v}
        check(vec, t, p, pred)
    print('Verified the two-sided counterexample and 3000 random binary cases.')
