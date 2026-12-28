"""Exact rank-table checks of the two-group obstruction and varying-prefix bound."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random


def subsets(mask):
    m = mask
    while m:
        yield m
        m = (m - 1) & mask
    yield 0


def leakage(r, groups):
    n = len(groups)
    full = (1 << n) - 1
    q = F(0)
    for i, j in combinations(range(n), 2):
        if groups[i] == groups[j]:
            continue
        x, y = 1 << i, 1 << j
        for s in subsets(full ^ x ^ y):
            if r[s | x] + r[s | y] > r[s] + r[s | x | y]:
                # j comes just after the specified earlier set, with i omitted.
                q += F(2, (n-1)*comb(n-2, s.bit_count()))
    k = 0
    for bits in product(range(2), repeat=max(groups)+1):
        a = sum(bits[g] << i for i, g in enumerate(groups))
        k = max(k, r[a]+r[full ^ a]-r[full])
    d = max(groups.count(g) for g in set(groups))
    assert 2*d*k <= 3*comb(2*d, d)*q, (n,groups,k,q,d,r[:16])
    return k, q


def binary(cols):
    spaces = [{0}]
    for x in cols:
        spaces += [s | {v ^ x for v in s} for s in spaces]
    return [len(s).bit_length()-1 for s in spaces]


if __name__ == '__main__':
    for d in range(1, 8):
        a = (1 << d)-1
        r = [min(d, int(bool(s & a)) + (s >> d).bit_count())
             for s in range(1 << (2*d))]
        assert leakage(r, [0]*d+[1]*d) == (1, F(4*d, comb(2*d, d)))
    rng = Random(390)
    peak = F(0)
    for _ in range(500):
        n = rng.randrange(4, 11)
        m = rng.randrange(2, n+1)
        groups = list(range(m)) + [rng.randrange(m) for _ in range(n-m)]
        d = max(groups.count(g) for g in set(groups))
        cols = [rng.randrange(32) for _ in range(n)]
        k, q = leakage(binary(cols), groups)
        if q:
            peak = max(peak, F(4*d*k, comb(2*d, d))/q)
    print('7 extremal examples and 500 binary partitions passed. '
          'Largest observed ratio to example:', peak)
