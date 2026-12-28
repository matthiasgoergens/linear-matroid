"""Enumerate every sample, comparing exact frequencies at each size and rank."""
from collections import Counter
from itertools import permutations, product
from math import comb
from random import Random

from check_batch_repair import vamos
from check_circuit_birth import binary


def check(rank, order):
    n = len(order)
    N, counts = Counter(), Counter()
    for bits in range(1 << n):
        S = set()
        d = 0
        for x in order:
            d += rank(S | {x}) == rank(S)
            if bits >> x & 1:
                S.add(x)
        j, h = rank(S), len(S)-rank(S)
        N[j,h] += 1
        counts[j,h,d] += 1
    a = Counter()
    for j in range(n+1):
        for h in reversed(range(n-j+1)):
            a[j,h] = N[j,h] - sum(comb(d,h)*a[j,d] for d in range(h+1,n-j+1))
            for d in range(n+1):
                assert counts[j,h,d] == comb(d,h)*a[j,d]
            assert sum((d-h)*counts[j,h,d] for d in range(n+1)) == (h+1)*N[j,h+1]
    return counts


if __name__ == '__main__':
    for cols in product(range(4),repeat=4):
        rank = binary(cols)
        reference = check(rank,range(4))
        for order in permutations(range(4)):
            assert check(rank,order) == reference
    rng = Random(381)
    reference = check(vamos,range(8))
    for _ in range(128):
        assert check(vamos,rng.sample(range(8),8)) == reference
    print('6144 binary orders and 128 Vámos shuffles passed')
