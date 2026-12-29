"""Exact checks for partial groups and the shared overflow example."""
from fractions import Fraction as F
from math import comb, prod
from random import Random

from check_leakage_rate import binary, subsets


def check(r, groups):
    n = len(r).bit_length()-1
    full = (1 << n)-1
    target = sum(groups)
    d = max(g.bit_count() for g in groups)
    p = q = F()
    for g in groups:
        for i in subsets(g):
            if i.bit_count() != 1:
                continue
            for a in subsets(full ^ i):
                if r[a | i] == r[a]:
                    continue
                p += F(1, n*comb(n-1, a.bit_count()))
                rest = full ^ (a | g)
                while rest:
                    j = rest & -rest
                    rest ^= j
                    if r[a | i | j] == r[a | j]:
                        q += F(1, (n-1)*comb(n-2, a.bit_count()))
    lo = r[full]-r[full ^ target]
    best = n
    # Group together contractions of equal size for all cutoff tests.
    sums = [0]*(n+1)
    for a in range(full+1):
        count = sum(r[a | g]-r[a] for g in groups)
        sums[a.bit_count()] += count
        best = min(best, count + 2*r[a]-lo)
    assert best >= 0
    for t in (F(1, 8), F(1, 3), F(2, 3)):
        cost = q/(d*t**(d-1))
        avg = sum(v*t**j*(1-t)**(n-j) for j, v in enumerate(sums))
        assert avg <= p+cost
        assert max(r[target]-p, p-lo) <= t*n+cost
        assert best <= 3*t*n+2*cost
    return q


def overflow(d, k, m):
    groups = [((1 << d)-1) << (i*d) for i in range(k)]
    r = []
    for a in range(1 << (m+k*d)):
        extra = (a >> (k*d)).bit_count()+sum(a & g == g for g in groups)
        r.append(a.bit_count()-max(0, extra-k))
    q = check(r, groups)
    assert r[sum(groups)]+r[-1-sum(groups)]-r[-1] == k
    assert q <= k*d*prod(F(k+i, m+1+i) for i in range(d-1))


if __name__ == '__main__':
    rng = Random(725)
    for _ in range(300):
        n = rng.randrange(3, 10)
        groups = {}
        for i in range(n-1):
            key = rng.randrange(n//2+1)
            groups[key] = groups.get(key, 0) | (1 << i)
        check(binary([rng.randrange(32) for _ in range(n)]), list(groups.values()))
    for d in range(1, 5):
        for k in (1, 2):
            overflow(d, k, 4)
    print('300 partial binary partitions and 8 overflow examples passed')
