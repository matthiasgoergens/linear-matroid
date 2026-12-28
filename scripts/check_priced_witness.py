"""All 3 by 3 active graphs, seeded prices and all greedy scan orders."""
from itertools import permutations, product
from random import Random

rows, keys = range(3), range(3, 6)
n = 6
orders = list(permutations(range(n)))
rng = Random(130)


def victims(edges, order):
    adj = [set() for _ in order]
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    killed = {}
    for x in order:
        if x not in killed:
            for y in adj[x]:
                killed.setdefault(y, x)
    return killed


def matching(price):
    # Zero-fill to a square and extend any partial matching by free edges.
    return max(sum(price.get(e, 0) for e in zip(rows, perm))
               for perm in permutations(keys))


def check(mask):
    # Choose a true order consistent with this active graph. Include
    # all potential inactive edges to exercise the band queries.
    edges = {e for i, e in enumerate(product(rows, keys)) if mask >> i & 1}
    rank = next(r for r in orders if all(r[x] > r[y] for x, y in edges))
    price = {(x, y): rng.choice([0, 1, 2, 3, 5, 20, 100])
             for x, y in product(rows, keys) if (x, y) in edges or rank[x] < rank[y]}
    optimal = matching({e: price[e] for e in edges})
    top = max((price[e] for e in edges), default=0)
    tape = rng.choice(orders)
    # Store thresholds in units of 1/n.
    for base in (top, 2*top+1, 5*top+3):
        level, area, upper = base, 0, n*base
        while 0 < level <= n*top:
            high = {e: 1 for e in edges if n*price[e] >= level}
            area += level * matching(high)
            upper += 2*level * len(victims(high, tape))
            level *= 2
        assert area <= 4*n*optimal and n*optimal <= upper
        if base == top:
            bound = upper  # n times the upper estimate U

    # delta = 1/2. First band below U/(2n), then ratio 3/2.
    def band(p):
        if not bound:
            return 0  # all active prices zero
        a, b, j = 2*n*n*p, bound, 0
        while a >= b:
            a, b, j = 2*a, 3*b, j+1
        return j

    index = {e: band(p) for e, p in price.items()}
    covers = {j: victims([e for e in edges if index[e] == j], tape)
              for j in sorted(set(index.values()))}
    total = 0
    for order in orders:
        killed = victims(edges, order)
        live = set(keys) - killed.keys()
        for x in killed.keys() & set(rows):
            first = price[x, killed[x]]
            total += first
            best = min(index[x, y] for y in live if (x, y) in edges)
            for j, cover in covers.items():
                candidates = live if x in cover else live & cover.keys()
                y = min((y for y in candidates if index.get((x, y)) == j),
                        key=rank.__getitem__, default=None)
                if y is not None and rank[y] < rank[x]:
                    assert j == best and (x, y) in edges
                    assert 2*n*n*price[x, y] <= 3*n*n*first + bound
                    break
            else:
                raise AssertionError("No witness for a victim")
    assert total <= len(orders)*optimal


if __name__ == '__main__':
    for mask in range(512):
        check(mask)
    print('512 active graphs x 720 pivot orders passed, including 3 scale checks per graph')
