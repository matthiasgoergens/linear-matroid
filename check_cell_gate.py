"""Adaptive cell tests using direct extrema and sampled witness records.

Cell order is public and independent of price. The samples include the real
order and respect the identified gate and prefix minima. This exercises the
proof invariants, not the cost of implementing the batched comparisons.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random

from check_gate_tail import greedy


def probe(forecast, weights, minima, price, b):
    # Prefix lengths 0 through lo pass and those from hi onwards fail.
    lo, hi = 0, len(minima)
    for _ in range(b):
        mass = Counter()
        for k, w in zip(forecast, weights):
            if lo < k < hi:
                mass[k] += w
        if not mass:
            break
        half = sum(mass.values()) // 2
        for k in sorted(mass):
            half -= mass[k]
            if half < 0:
                break
        if price < minima[k]:
            lo = k
        else:
            hi = k
    unresolved = [lo < k < hi for k in forecast]
    total = sum(weights)
    for j, u in enumerate(unresolved):
        if u:
            weights[j] *= 1 + 2**b
    assert sum(weights) <= 2 * total
    return lo, unresolved


def trial(columns, gates, cells, order, rng, stats, b, t=3):
    n = len(order)
    ground = frozenset(order)
    optimum = greedy(columns, order, ground)
    price = {x: i for i, x in enumerate(order)}
    pred = [set() for _ in order]

    def minimum(row):
        if not row:
            return None
        a = min(row, key=price.get)
        for y in row:
            if a != y:
                pred[y].add(a)
        return a

    heads = list(map(minimum, gates))
    rows = [[minimum(c[:k]) for k in range(len(c)+1)] for c in cells]
    prices = [[price.get(y, n) for y in row] for row in rows]

    @lru_cache(None)
    def rank(s):
        return len(greedy(columns, order, s))

    menu = [[] for _ in order]
    for x in order:
        usable = [i for i, c in enumerate(cells) if x not in c]
        for d in range(3):
            for ids in combinations(usable, d):
                for sizes in product(*(range(1, len(cells[i])+1) for i in ids)):
                    parts = tuple(zip(ids, sizes))
                    base = ground.difference(*(cells[i][:k] for i, k in parts))
                    for g, gate in enumerate(gates):
                        rem = base.difference(gate)
                        if x in rem and rank(rem) > rank(rem - {x}):
                            keys = {heads[g], *(rows[i][k] for i, k in parts)} - {None}
                            menu[x].append((g, parts, keys))
        stats['claims'] += len(menu[x])

    def record(seq):
        cost = {x: 1 << (n-i) for i, x in enumerate(seq)}
        ans = []
        for x in range(n):
            best = min(menu[x], key=lambda c: sum(cost[y] for y in c[2]), default=None)
            ans.append(best[1] if best and all(cost[y] < cost[x] for y in best[2]) else None)
        return tuple(ans)

    records = [record(order)]
    for _ in range(23):
        seq = []
        while len(seq) < n:
            seq.append(rng.choice([x for x in ground - set(seq) if pred[x] <= set(seq)]))
        records.append(record(seq))
    records = list(dict.fromkeys(records))
    weights, errors = [1]*len(records), [0]*len(records)
    rows_seen = 0
    live = {x: (menu[x], {}, False) for x in range(n)}
    for _ in range(t):
        pending = {}
        for x, (claims, active, lost) in live.items():
            pick = max(claims, key=lambda c: price.get(heads[c[0]], n), default=None)
            if not pick or price.get(heads[pick[0]], n) <= price[x]:
                if records[0][x] is not None:
                    assert lost
                    stats['missed'] += 1
                continue
            stats['reuse'] += any(i in active for i, _ in pick[1])
            bad = {i for i, k in pick[1] if prices[i][k] < price[x]}
            if not bad:
                assert x in optimum and records[0][x] is not None
                stats['certified'] += 1
                continue
            assert bad.isdisjoint(active)
            deleted = set().union(*(cells[i] for i in bad))
            assert x in greedy(columns, order, ground - deleted)
            for i in sorted(bad):
                fc = [dict(r[x] or ()).get(i, 0) for r in records]
                active[i], u = probe(fc, weights, prices[i], price[x], b)
                rows_seen += 1
                errors = [a + z for a, z in zip(errors, u)]
                if fc[0] > active[i]:
                    assert u[0]
                    lost = True
            claims = [c for c in claims if all(k <= active.get(i, k) for i, k in c[1])]
            pending[x] = claims, active, lost
        live = pending
    stats['false'] += len(set(live) - optimum)
    assert 2**(b * max(errors)) <= len(records) * 2**rows_seen
    stats['rows'] += rows_seen
    stats['unresolved actual'] += errors[0]
    stats['instances'] += 1


if __name__ == '__main__':
    rng, stats = Random(731), Counter()
    # A parallel pair and two more paths. The first full cell fails at a,
    # yet a shorter prefix combined with the second cell can pass.
    # Try every order preserving w > y > a and z > b.
    for seq in permutations(range(6)):
        x, w, y, a, z, b = range(6)
        if seq.index(a) < seq.index(y) < seq.index(w) and seq.index(b) < seq.index(z):
            trial([8, 8, 1, 2, 9, 10], [()], [[w, y, a], [z, b]], seq, rng, stats, 1)
    for _ in range(500):
        n = rng.randint(5, 10)
        dim = rng.randint(2, n)
        columns = [rng.getrandbits(dim) for _ in range(n)]
        gates = [()] + [rng.sample(range(n), rng.randint(1, n)) for _ in range(3)]
        cells = [rng.sample(range(n), rng.randint(1, 5)) for _ in range(n)]
        trial(columns, gates, cells, rng.sample(range(n), n), rng, stats, rng.randint(1, 3))
    print(dict(stats))
    assert stats['unresolved actual'] >= stats['missed'] > 0
    assert stats['reuse'] and stats['false'] and stats['certified']
