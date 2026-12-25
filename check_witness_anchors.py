"""Enumerate orders and samples, including the adaptive reference choice."""
from itertools import combinations, permutations
from random import Random
from check_range_cube import greedy


def trial(rng, n, density, k):
    labels = range(n)
    pred = [set() for _ in labels]
    for y in labels:
        for x in range(y):
            if rng.random() < density:
                pred[y].update({x} | pred[x])
    cols = [rng.randrange(1, 1 << (n//2)) for _ in labels]
    orders = [a for a in permutations(labels)
              if all(a[x] < a[y] for y in labels for x in pred[y])]
    bases = {a: greedy(sorted(labels, key=a.__getitem__), cols) for a in orders}
    vc = max(s.bit_count() for s in range(1 << n)
             if len({s & b for b in bases.values()}) == 1 << s.bit_count())
    # Compute the largest chain-start rank for each endpoint before sampling.
    start = {}
    for a in orders:
        v = a
        for _ in range(k):
            v = [max((v[x] for x in pred[y]), default=-1) for y in labels]
        start[a] = v
    checks = delayed = adaptive = 0
    for m in range(n+1):
        miss = errors = 0
        for sample in combinations(labels, m):
            groups = {}
            for a in orders:
                sig = tuple(sorted(sample, key=a.__getitem__))
                groups.setdefault(sig, []).append(a)
            for sig, group in groups.items():
                def risk(a):
                    return {y for y in labels if start[a][y] >= 0 and
                            all(a[x] < start[a][y] for x in sample
                                if x in pred[y] or x == y)}
                b = min(group, key=lambda a: len(risk(a)))
                adaptive += b != group[0]

                def clock(a):
                    return [a[x] + n*sum(a[z] < a[x] for z in sample)
                            if x not in sample else n + (n+1)*sig.index(x)
                            for x in labels]

                for a in group:
                    checks += 1
                    g, h = clock(a), clock(b)
                    assert all(g[x] == h[x] for x in sample)
                    c = list(map(min, g, h))
                    for u, f in [(a, g), (b, h)]:
                        for _ in range(k):
                            f = [max([c[y]] + [f[x] for x in pred[y]]) for y in labels]
                        late = {y for y in labels if f[y] != c[y]}
                        assert late <= risk(u)
                        delayed += len(late)
                    err = (bases[a] & ~bases[b]).bit_count()
                    assert err <= 2*(k*vc + len(risk(a)))
                    errors += err
                    miss += len(risk(a))
        from math import comb
        assert miss <= n*len(orders)*comb(n-k-1, m)
        assert errors <= 2*(k*vc*len(orders)*comb(n, m) + miss)
    return checks, delayed, adaptive


if __name__ == '__main__':
    rng = Random(2718)
    results = [trial(rng, 6, rng.uniform(.2, .8), i % 3) for i in range(42)]
    totals = tuple(map(sum, zip(*results)))
    assert all(totals)
    print('orders x samples, delayed endpoints, changed reference:', totals)
