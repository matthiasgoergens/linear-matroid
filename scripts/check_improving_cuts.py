"""Exhaustive checks of crossing improvement matchings on small binary matroids."""
from itertools import permutations, product
from random import Random

from check_boundary import greedy


def partitions(n, labels=()):
    if len(labels) == n:
        yield labels
        return
    for i in range(max(labels, default=-1)+2):
        yield from partitions(n, labels+(i,))


def matching(edges):
    if not edges:
        return 0
    b, x = edges[0]
    return max(matching(edges[1:]), 1 + matching(
        [(i, j) for i, j in edges if b != i and x != j]))


def check(cols, r, order, groups):
    basis = set(range(r))
    truth = greedy(cols, (), order)
    position = {x: i for i, x in enumerate(order)}
    bad = [(b, x) for b in basis for x in range(r, len(cols))
           if position[x] < position[b] and (cols[x] >> b) & 1]
    crossing = [(b, x) for b, x in bad if groups[b] != groups[x]]
    predicted = set()
    for group in set(groups):
        inside = [i for i in order if groups[i] == group]
        win = greedy(cols, basis.difference(inside), inside)
        if all(groups[b] != group for b, _ in crossing):
            assert win <= truth
        predicted.update(win)
    assert len(predicted) == r
    error = len(predicted - truth)
    cover = matching(crossing)
    assert error <= cover
    return int(cover > 0 and error == cover), int(not predicted == greedy(cols, (), predicted))


if __name__ == '__main__':
    rng = Random(283)
    tested = tight = dependent = 0
    parts = list(partitions(5))
    for a, b in product(range(8), repeat=2):
        for order in permutations(range(5)):
            for groups in parts:
                t, d = check([1, 2, 4, a, b], 3, order, groups)
                tested += 1
                tight += t
                dependent += d
    for _ in range(2500):
        n = rng.randint(6, 12)
        r = rng.randint(1, n-1)
        cols = [1 << i for i in range(r)] + [rng.randrange(1 << r) for _ in range(n-r)]
        t, d = check(cols, r, rng.sample(range(n), n), [rng.randrange(4) for _ in range(n)])
        tested += 1
        tight += t
        dependent += d
    print(tested, 'cases,', tight, 'positive tight,', dependent, 'dependent predictions')
