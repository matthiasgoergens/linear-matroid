"""Exhaustive orders on small binary matroids. Run from the repository root."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations


def independent(columns, labels):
    span = {0}
    for x in labels:
        if columns[x] in span:
            return False
        span |= {v ^ columns[x] for v in span}
    return True


def basis(columns, order):
    b = frozenset()
    for x in order:
        if independent(columns, b | {x}):
            b |= {x}
    return b


def diameter(possible):
    bases = sorted(set(possible.values()), key=sorted)
    return max((a ^ b for a in bases for b in bases), key=len)


def run(possible, true, streams, horizon):
    known = set()
    credit = defaultdict(Fraction)
    time = work = Fraction()
    while True:
        diff = diameter(possible)
        if time == horizon or not diff:
            return len(known), work, len(diff)
        rates = Counter()
        for x in diff:
            for e in streams[x]:
                if e not in known:
                    rates[e] += 1
                    break
        dt = min([horizon-time] + [(1-credit[e])/r for e, r in rates.items()])
        assert dt > 0
        time += dt
        work += dt*len(diff)
        for e, r in rates.items():
            credit[e] += dt*r
            if credit[e] == 1:
                known.add(e)
                i, j = e
                possible = {p: b for p, b in possible.items()
                            if (p.index(i) < p.index(j)) == (true.index(i) < true.index(j))}


def check(columns):
    labels = range(len(columns))
    pairs = list(combinations(labels, 2))
    orders = {p: basis(columns, p) for p in permutations(labels)}
    trials = 0
    for streams in ([pairs]*len(labels),
                    [sorted(pairs, key=lambda e: (x not in e, sum(e))) for x in labels],
                    [pairs[x:] + pairs[:x] for x in labels],
                    [[e for e in pairs if x in e and sum(e) % 2] for x in labels]):
        for true, g in orders.items():
            edges = {e for e in pairs if len(g.intersection(e)) == 1
                     and independent(columns, g.symmetric_difference(e))}
            # All exception sets. Pick the shortest prefixes giving direct evidence.
            bounds = []
            for mask in range(1 << len(labels)):
                needed = {e for e in edges if all(not (mask >> i & 1) for i in e)}
                union = set()
                for x, path in enumerate(streams):
                    todo = {e for e in needed if x in e}
                    for e in path:
                        if not todo:
                            break
                        union.add(e)
                        todo.discard(e)
                    if todo:
                        break
                else:
                    bounds.append((len(union), 4*bin(mask).count('1')))
            for horizon in (1, 2, 5, 11):
                queries, work, d = run(orders, true, streams, horizon)
                assert max(queries, horizon*d) <= work <= min(v+horizon*c for v, c in bounds)
                trials += 1
    return trials


if __name__ == '__main__':
    print(sum(check(c) for c in [(1, 2, 3), (1, 2, 1, 2), (1, 2, 3, 4, 7),
                                  (0, 1, 1, 2, 3)]), "clock runs passed")
