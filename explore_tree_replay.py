"""Exhaustive check of the width-one deletion score in TREE_REPLAY.md."""
from itertools import combinations, permutations, product


def subsets(xs):
    for r in range(len(xs) + 1):
        yield from map(frozenset, combinations(xs, r))


def covers(order, cuts):
    """Enumerate every permitted graph, then its minimum reversal cover."""
    arcs = list(combinations(order, 2))
    deletions = list(subsets(order))
    graphs = []
    for graph in subsets(arcs):
        for cut in cuts:
            across = [(x, y) for x, y in graph if x in cut and y not in cut]
            if any((x, v) not in graph for (x, _), (_, v) in product(across, repeat=2)):
                break
        else:
            graphs.append(graph)
    for q in permutations(order):
        false = {(y, x) for x, y in combinations(q, 2)}
        yield q, max(next(len(z) for z in deletions
                          if all(x in z or y in z for x, y in graph & false))
                     for graph in graphs)


def check():
    labels = frozenset(range(4))
    count = 0
    # Four leaves have three unrooted binary shapes. Smaller restrictions
    # have unique shape. Include both orientations of each tree edge.
    for mate in (1, 2, 3):
        sides = [frozenset([x]) for x in labels] + [frozenset([0, mate])]
        cuts = sides + [labels - s for s in sides]
        scores = {}
        for live in subsets(labels):
            orders = list(permutations(live))
            d = {p: dict(covers(p, cuts)) for p in orders}
            scores[live] = d
            for p, q, r in product(orders, repeat=3):
                assert d[p][r] <= d[p][q] + d[q][r]
                count += 1
            for x in live:
                smaller = scores[live - {x}]
                for p, q in product(orders, repeat=2):
                    low = smaller[tuple(i for i in p if i != x)][tuple(i for i in q if i != x)]
                    assert low <= d[p][q] <= low + 1
    print(f"Passed {count} triangle checks and all single-leaf restrictions.")


if __name__ == "__main__":
    check()
