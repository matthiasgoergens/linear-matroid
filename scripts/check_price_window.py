"""Exact integration over one price in the two-quota example."""
from fractions import Fraction as Q
from itertools import product


def check(prices):
    scores = sorted((sum(i*j for i, j in zip(prices, signs))
                     for signs in product((-1, 1), repeat=len(prices))), reverse=True)
    assert len(set(scores)) == len(scores)
    gaps = [a-b for a, b in zip(scores, scores[1:])]
    assert all(0 < g <= 2 for g in gaps)
    # At a negative price the count changes only when the prefix balance
    # leaves or returns to zero. Its number of excursions is fixed between
    # consecutive gap thresholds. Recompute the count directly by merging.
    boundaries = sorted({Q(0), Q(1)} | {g/2 for g in gaps})
    ties = {(a-b)/2 for a in scores for b in scores}
    mean = Q(0)
    for lo, hi in zip(boundaries, boundaries[1:]):
        u = (lo+hi)/2
        while u in ties:
            u = (lo+u)/2
        for direction in (-1, 1):
            order = sorted(((r+sign*direction*u, sign) for r in scores
                            for sign in (-1, 1)), reverse=True)
            diff = count = 0
            for _, side in order:
                count += (diff >= 0) != (diff+side >= 0)
                diff += side
            assert count == (0 if direction == 1 else 2+2*sum(g > 2*u for g in gaps))
            mean += (hi-lo)*count/2
    assert mean == 1+sum(map(abs, prices))


if __name__ == '__main__':
    for n in range(8):
        check([Q(2**n-2**i, 2**n+1) for i in range(n)])
    print('Checked conditional means for 1 through 8 cuts')
