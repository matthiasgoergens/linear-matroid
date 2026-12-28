"""Exact small checks of overlapping-group training and colour coverage."""
from itertools import combinations, product
from random import Random

from check_short_release import span, subsets


def check(cols, order, groups):
    rows = frozenset(range(5))
    masks = subsets(rows)
    free = {}
    for t in masks:
        space = span(cols[i] for i in rows-t)
        ans = set()
        for i in order:
            if cols[i] not in space:
                ans.add(i)
                space |= {a ^ cols[i] for a in space}
        free[t] = ans
    ids = frozenset(range(len(groups)))
    parts = subsets(ids)
    def union(a):
        return frozenset().union(*(groups[j] for j in a))
    # Condition on the union of training and test being all group indices.
    # Make training exactly the complement, at the extremal test bias 1/4.
    errors = [0]*len(cols)
    for a in parts:
        base = union(ids-a)
        pool = set.union(free[base], *(free[base | g] for g in groups))
        for y in free[union(a)] - pool:
            errors[y] += 3**len(ids-a)
    assert max(errors)*16 <= 4**len(ids)

    small = [t for t in masks if len(t) <= 2]
    reports = {a: set.union(*(free[union(a) | t] for t in small)) for a in parts}
    target = set.union(*(reports[frozenset([i])] for i in ids))
    for a in parts:
        assert target <= reports[a] | reports[ids-a] <= free[rows]

    # Independent singleton colours, without access to the witness graph.
    edges = {y: set() for y in free[rows]}
    for t in masks:
        if len(t) == 4:
            for y in free[t]:
                edges[y].update(combinations(sorted(t), 2))
    counts = [0]*len(cols)
    augmented = {a: set.union(*(free[a | t] for t in small)) for a in masks}
    for colours in product(range(3), repeat=len(rows)):
        covered = set.union(*(augmented[frozenset(i for i in rows if colours[i] == c)]
                              for c in range(3)))
        for y in covered:
            counts[y] += 1
    for y, graph in edges.items():
        assert counts[y]*(3+len(graph)) >= len(graph)*3**len(rows)


if __name__ == '__main__':
    rng = Random(81)
    for _ in range(100):
        groups = [frozenset(rng.sample(range(5), rng.randint(1, 3))) for _ in range(6)]
        groups.append(groups[0])
        check([1, 2, 4, 8, 16] + rng.choices(range(32), k=5), rng.sample(range(10), 10), groups)
    print("100 rank-five inputs passed with overlapping and repeated groups")
