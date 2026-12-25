"""Exact integration of shifted priority experiments, including clipped thresholds."""
from fractions import Fraction as F
from math import prod
from random import Random
from check_batch_repair import vamos
from check_boundary import greedy


def integral(values):
    # Integrate the interpolating polynomial on [0,1] at equispaced points.
    n = len(values) - 1
    result = 0
    for i, value in enumerate(values):
        poly = [F(1)]
        for j in range(n + 1):
            if i != j:
                poly = [(n*a-j*b)/(i-j) for a,b in zip([0]+poly, poly+[0])]
        result += value * sum(c/(k+1) for k,c in enumerate(poly))
    return result


def check(rank, p):
    n = len(p)
    full = (1 << n)-1
    r = [rank({i for i in range(n) if s >> i & 1}) for s in range(full+1)]
    breaks = sorted({t-x for x in p for t in (0, 1)})
    masks = range(full+1)
    # Integrate prefix probabilities. Also integrate probabilities excluding
    # i,j over their common active window for the mixed rank difference.
    prob = [0]*(full+1)
    q = [[0]*n for _ in p]
    for a,b in zip(breaks, breaks[1:]):
        rates = [[max(0,min(1,a+(b-a)*k/n+x)) for x in p] for k in range(n+1)]
        w = [(b-a)*integral([F(i==k) for i in range(n+1)]) for k in range(n+1)]
        for z,weight in zip(rates,w):
            v = [weight]
            for x in z:
                v = [t*(1-x) for t in v]+[t*x for t in v]
            for s in masks:
                prob[s] += v[s]
        for i in range(n):
            for j in range(i):
                bits = (1 << i) | (1 << j)
                if any(a < -p[x] or b > 1-p[x] for x in (i,j)):
                    continue
                for s in masks:
                    if s & bits:
                        continue
                    if r[s | 1<<i]+r[s | 1<<j] > r[s]+r[s | bits]:
                        q[i][j] += sum(c*prod(z[x] if s >> x & 1 else 1-z[x]
                                             for x in range(n) if x not in (i,j))
                                       for z,c in zip(rates,w))
                q[j][i] = q[i][j]
    assert all(sum(row) <= 1 for row in q)
    for cut in range(1,full):
        gap = sum(prob[s]*(r[s]-r[s & cut]-r[s | cut]+r[cut]) for s in masks)
        cost = sum(q[i][j]**3 for i in range(n) for j in range(n)
                   if (cut >> i ^ cut >> j) & 1)
        assert cost <= 12*gap
        if n == 2:
            assert cost == 12*gap == 2
    return full-1


if __name__ == '__main__':
    rng = Random(707)
    total = check(lambda s: int(bool(s)), [F(1,2)]*2)
    total += check(vamos, [F(1,2)]*8)
    for _ in range(24):
        cols = [rng.randrange(8) for _ in range(6)]
        rank = lambda s: len(greedy(cols, (), s))
        total += check(rank, [F(rng.randrange(5),4) for _ in cols])
    print(total, 'ordered binary splits checked with exact rational integration')
