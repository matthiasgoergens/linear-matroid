"""Compare two-price summaries and a common paid prefix with all path tilings."""
from itertools import combinations
from random import Random
from check_path_shortcuts import compress


def summaries(nodes):
    # Prices positive. Node indices are in reverse topological order.
    stats = [(0, 0)]
    for x, y, allowed, children in nodes:
        a = max(stats[c][0] for c in children)
        b = max(stats[c][1] for c in children)
        t = max(a, min(y, b) if b else y)
        # A sink is represented by children [0] alone.
        bad = a if allowed else t
        stats.append((bad if bad > x else 0, t))
    return stats


def pick(trunk, a, b):
    costs, _ = compress(trunk, lambda x,y: x < y)

    def plan(k):
        return {i for i, j, pay in compress(trunk[:k], lambda x,y: x < y)[1] if pay}

    def crossing(t):
        return min((i for i, (x, _) in enumerate(trunk) if x > t),
                   key=costs.__getitem__, default=None)

    first = crossing(b)
    direct = None if first is None else plan(first)
    if not a:
        joint = plan(len(trunk))
    else:
        entries = {i: costs[i] for i, (x, _) in enumerate(trunk) if x > a}
        best, tiles = compress(trunk, lambda x,y: x < y, entries)
        joint = None if not tiles else plan(tiles[0][0]) | {i for i,j,pay in tiles if pay}
        assert joint is None or len(joint) == best[-1]
    return min((s for s in (direct,joint) if s is not None), key=len, default=None)


def feasible(seq, incoming=0):
    reached = not incoming
    for x, y, allow in seq:
        if reached:
            incoming = max(incoming, x)
        reached = (reached and allow) or incoming > y
    return reached


def check(trunk, nodes):
    stats = summaries(nodes)
    paths = [[]]
    for i, (x, y, allow, children) in enumerate(nodes, 1):
        paths.append([[(x,y,allow)]+tail for c in children for tail in (paths[c] or [[]])])
        thresholds = [(min(z[1] for j,z in enumerate(path) if feasible(path[j+1:])),
                       feasible(path)) for path in paths[i]]
        assert stats[i] == (max((t for t, ok in thresholds if not ok), default=0),
                            max(t for t, ok in thresholds))

    def works(s):
        prefix = [(x,y,j in s) for j,(x,y) in enumerate(trunk)]
        return all(feasible(prefix + path) for path in paths[-1])

    plan = pick(trunk, *stats[-1])
    opt = next((k for k in range(len(trunk)+1)
                if any(works(s) for s in combinations(range(len(trunk)), k))), None)
    assert (plan is None) == (opt is None)
    if plan is not None:
        assert works(plan) and len(plan) == opt
    return int(plan is not None and len(plan) > opt)


if __name__ == '__main__':
    rng = Random(1229)
    gap = 0
    for _ in range(12000):
        k, n = rng.randrange(8), rng.randrange(1,10)
        prices = iter(rng.sample(range(1, 2*(k+n)+1), 2*(k+n)))
        trunk = [(next(prices), next(prices)) for _ in range(k)]
        nodes = []
        for i in range(n):
            children = [j for j in range(1,i+1) if rng.randrange(2)] or [0]
            nodes.append((next(prices), next(prices), rng.randrange(2), children))
        gap += check(trunk, nodes)
    print('12000 instances, suboptimal plans:', gap)
