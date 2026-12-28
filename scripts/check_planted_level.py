"""Exhaust the dyadic matching choices and test permutations for one parent."""
from itertools import permutations, product
from math import comb, factorial


def plans(ids, depth=0):
    if len(ids) == 1:
        yield ()
        return
    k = len(ids) // 2
    left, right = ids[:k], ids[k:]
    for a, b, ordered in product(plans(left, depth+1), plans(right, depth+1),
                                 permutations(right)):
        yield a + b + tuple((i, j, depth) for i, j in zip(left, ordered))


def check(s):
    m = 2**s
    pairs = s*m//2
    ids = tuple(range(m))
    hist = [0]*(pairs+1)
    fixed = []
    for matching in plans(ids):
        assert len(matching) == pairs
        assert {(i, d) for a, b, d in matching for i in (a, b)} == set(product(ids, range(s)))
        assert all(a < b for a, b, _ in matching)
        near = 0
        for ranks in permutations(ids):
            errors = sum(ranks[a] > ranks[b] for a, b, _ in matching)
            hist[errors] += 1
            near += 8*errors <= pairs
        fixed.append(near)
    total = len(fixed)*factorial(m)
    assert all(h * 2**pairs == total * comb(pairs, i) for i, h in enumerate(hist))
    assert min(fixed)*len(fixed) <= sum(fixed)
    print(f'{m} children, {len(fixed)} plans, {total} tests, near counts {min(fixed)}..{max(fixed)}')


if __name__ == '__main__':
    for depth in range(1, 4):
        check(depth)
