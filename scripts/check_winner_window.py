"""Check the traversal on fixed orders, using slices as median splits."""
from collections import Counter
from itertools import permutations
from random import Random
from check_batch_repair import scan, vamos
from check_release_context import subsets, greedy


def run(rank, order, start, s):
    r = rank(frozenset(order))
    def wanted(i):
        return (i-start) % r < s

    def visit(C, cell):
        lo = rank(C)
        hi = rank(C.union(cell))
        if not any(map(wanted, range(lo, hi))):
            return set(), 0
        if len(cell) <= s:
            winners = scan(rank, C, cell)
            accepted = [x for x in cell if x in winners]
            return {x for i, x in enumerate(accepted, lo) if wanted(i)}, len(cell)
        mid = len(cell)//2
        left, a = visit(C, cell[:mid])
        right, b = visit(C.union(cell[:mid]), cell[mid:])
        return left | right, a+b

    return visit(frozenset(), order)


def check(rank, order):
    G = scan(rank, frozenset(), order)
    W = [x for x in order if x in G]
    r = len(W)
    for s in range(1, r+1):
        counts = Counter()
        volume = 0
        for u in range(r):
            batch, size = run(rank, order, u, s)
            assert batch == set((W+W)[u:u+s])
            counts.update(batch)
            volume += size
        assert counts == {x: s for x in W}
        assert volume <= len(order)*s + 2*s*r
    return r*r


if __name__ == '__main__':
    tests = 0
    for mask in range(16):
        cols = [1, 2, mask & 3, mask >> 2, 3]
        table = {a: len(greedy(cols, (), a)) for a in subsets(range(5))}
        for order in permutations(range(5)):
            tests += check(table.__getitem__, order)
    rng = Random(733)
    for _ in range(100):
        tests += check(vamos, rng.sample(range(8), 8))
    tests += check(lambda a: len(a & {1, 2, 5, 1022, 1023}), list(range(1024)))
    print(tests, 'windows checked')
