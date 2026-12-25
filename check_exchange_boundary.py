"""Test brackets for every block and recursive reuse of certified labels.

Subsolve sizes count the free labels visited by the two endpoint calls.
The reference oracle uses the full order, so this is no comparison timing.
"""
from itertools import combinations, permutations
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy


def subsets(a):
    for k in range(len(a)+1):
        yield from map(frozenset, combinations(a, k))


def check(basis, order, solve, exchanges, rng, exhaustive):
    e = frozenset(order)
    outsiders = e - basis
    edges = {(b, x) for b, x in exchanges if order.index(x) < order.index(b)}
    cache = {}

    def free(v):
        if v not in cache:
            cache[v] = solve(basis-v, [x for x in order if x in v])
        return cache[v]

    def boundary(u):
        rows = frozenset(b for b, x in edges if x in u and b not in u)
        cols = frozenset(x for b, x in edges if b in u and x not in u)
        lo, hi = free(u | cols) & u, free(u | rows) & u
        assert lo == free(u | outsiders) & u
        assert hi == free(u | basis) & u
        assert lo <= free(e) & u <= hi
        assert len(hi - lo) <= len(rows) + len(cols)
        if exhaustive:
            for more in subsets(e-u):
                assert lo <= free(u | more) & u <= hi
            cross = [(b, x) for b, x in edges if (b in u) != (x in u)]
            assert all(any(b not in c and x not in c for b, x in cross)
                       for c in subsets(e) if len(c) < len(hi-lo))
        return lo, hi, rows, cols

    if exhaustive:
        for u in subsets(e):
            boundary(u)

    def visit(labels):
        u = frozenset(labels)
        fixed, dropped = set(), set()
        volume = borders = 0
        if len(labels) > 1:
            pivot = rng.randrange(1, len(labels))
            for child in (labels[:pivot], labels[pivot:]):
                a, d, m, b = visit(child)
                fixed.update(a)
                dropped.update(d)
                volume += m
                borders += b
        lo, hi, rows, cols = boundary(u)
        for ext, expected in ((cols, lo), (rows, hi)):
            v = u | ext
            pool = v - fixed - dropped
            volume += len(pool)
            got = fixed | solve((basis-v) | fixed, [x for x in order if x in pool])
            assert got == free(v) and got & u == expected
        return lo, u-hi, volume, borders + len(rows) + len(cols)

    winners, losers, size, total = visit(rng.sample(order, len(order)))
    assert winners == free(e) and losers == e-winners
    assert size <= 2*len(e) + 3*total
    return size


def test():
    rng = Random(930212)
    volume = 0
    for mask in range(64):
        columns = [1, 2, 4, mask & 7, mask >> 3]
        edges = [(b, x) for b in range(3) for x in (3, 4) if columns[x] >> b & 1]
        for order in permutations(range(5)):
            volume += check(frozenset(range(3)), order, lambda c, x: greedy(columns, c, x),
                            edges, rng, True)
    for _ in range(1000):
        order = rng.sample(range(8), 8)
        basis = frozenset(scan(vamos, set(), rng.sample(range(8), 8)))
        edges = [(b, x) for b in basis for x in set(order)-basis
                 if vamos((basis-{b}) | {x}) == len(basis)]
        volume += check(basis, order, lambda c, x: scan(vamos, c, x), edges, rng, False)
    print('7680 exhaustive binary cases and 1000 Vamos cases passed,',
          volume, 'total free labels in endpoint calls')


if __name__ == '__main__':
    test()
