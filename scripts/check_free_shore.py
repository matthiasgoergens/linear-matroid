"""Exhaust all covers and orders on seeded small submodular ideal tables."""
from collections import Counter
from itertools import permutations
from random import Random

from check_drop_merge import bits, greedy, subsets

rng = Random(630215)
stats = Counter()


def check(n, req, f):
    all_keys = (1 << n) - 1
    keys = list(bits(all_keys))
    edges = set()
    spans = {}
    for x in keys:
        contexts = [s for s in f if not s & x and s | x in f]
        values = [f[s | x] - f[s] for s in contexts]
        spans[x] = max(values) - min(values)
        for s in contexts:
            for y in bits(all_keys ^ (s | x)):
                if s | y in f and f[s | x] + f[s | y] > f[s] + f[s | x | y]:
                    edges.add(x | y)
    orders = {}
    for order in permutations(keys):
        if all(req[x] & sum(order[i:]) == 0 for i, x in enumerate(order)):
            orders[order] = greedy(f, order)
    forecast = orders[tuple(keys)]
    stats['tables'] += 1
    for w in subsets(all_keys):
        if not all(w & e for e in edges):
            continue
        shore = list(bits(all_keys ^ w))
        r = sum(spans[x] for x in bits(w))
        stats['covers'] += 1
        for order, true in orders.items():
            outside = [x for x in order if x & w]
            early, late = {}, {}
            for x in keys:
                early[x] = max([i for i, y in enumerate(outside, 1)
                                if x == y or req[x] & y] + [0])
                late[x] = min([i for i, y in enumerate(outside, 1)
                               if x == y or req[y] & x] + [len(outside)+1])
            a = orders[tuple(sorted(keys, key=lambda x: (early[x], not x & w, x)))]
            b = orders[tuple(sorted(keys, key=lambda x: (late[x], bool(x & w), x)))]
            assert all(a[x] >= true[x] >= b[x] for x in shore)
            cost = sum(a[x] - b[x] for x in shore)
            assert cost <= r
            for v, owner in [(a, early), (b, late)]:
                assert sum(max(0, v[x] - forecast[x]) for x in keys) <= r
                delta = Counter()
                for x in keys:
                    delta[owner[x]] += v[x] - forecast[x]
                assert sum(map(abs, delta.values())) <= 2*r
            stats['sandwiches'] += 1
            stats['sharp'] += cost == r > 0
            stats['multiple units'] += any(a[x] - b[x] > 1 for x in shore)


if __name__ == '__main__':
    for t in range(40):
        n = 5
        req = {}
        for x in bits((1 << n)-1):
            req[x] = 0
            for y in req:
                if x != y and rng.randrange(4) == 0:
                    req[x] |= req[y] | y
        rows = [({x: rng.randrange(4) if t % 2 else 1 for x in req}, rng.randrange(1, 7))
                for _ in range(1 + (t % 2))]
        f = {s: sum(min(c, sum(w[x] for x in bits(s))) for w, c in rows)
             for s in subsets((1 << n)-1) if all(req[x] & ~s == 0 for x in bits(s))}
        check(n, req, f)
    print(dict(stats))
