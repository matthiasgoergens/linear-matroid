"""Check the static grid prediction and the shared mass budget."""
from bisect import bisect_right
from itertools import combinations_with_replacement, product
from random import Random


def grids(n):
    cases = 0
    intervals = list(combinations_with_replacement(range(n), 2))
    for (a, b), (l, u), k in product(intervals, intervals, range(1, n+2)):
        step = (b-a+k) // k
        grid = set(range(a, b+1, step)) | {b}
        assert len(grid) <= k+1
        good = (l == u and a <= l <= b) or (a < l and u < b and k*(u-l+1) < b-a+1)
        if good:
            continue
        for source in range(a, b+1):
            if not l <= source <= u:
                continue
            assert l < u and any(l <= x <= u for x in grid)
            # Prices can lie on either side of the source. Add distractors.
            thresholds = sorted(grid | {0, n-1, (a+b)//2, (l+u)//2})
            for price in range(l, u+1):
                i = bisect_right(thresholds, price)
                assert any(l <= x <= u for x in thresholds[max(i-1, 0):i+1])
                cases += 1
    return cases


def budgets():
    rng = Random(3451)
    for _ in range(2000):
        r = rng.randint(1, 50)
        b = rng.randint(1, 20)
        w = rng.randrange(1, 1 << 48)
        initial = w
        for _ in range(r):
            hit = rng.randrange(initial // (r * (1 << b)) + 1)
            assert hit * r * (1 << b) <= initial
            w += ((1 << b)-1)*hit
        assert w <= 2*initial


if __name__ == '__main__':
    budgets()
    print('Tested 2000 batches and', grids(12), 'interval predictions.')
