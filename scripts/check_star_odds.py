"""Exact finite threshold averages for a star repair after the pivot scan."""
from fractions import Fraction as Q
from itertools import product
from random import Random

A = Q(91, 200)


def cdf(x):
    return min(1, A*x/(1-x)) if x < 1 else 1


def check(m, n, edges, prices, victims):
    rows, cols = range(m), range(m,m+n)
    labels = range(m+n)
    # Prices are normalised by t. Values above one can be capped.
    z = prices
    light = {(i,j) for i,j in edges if z[i]+z[j] < 1}
    u = set(victims)
    for j in cols:
        if j in u:
            continue
        r = sorted((i for i in rows if i not in u and (i,j) in light),key=z.__getitem__)
        if len(r) >= 3 and sum(z[i] for i in r[:3])+z[j] < 1:
            u.update([j,*r[:3]])
    p = [cdf(z[i]) if i<m else 1-cdf(1-z[i]) for i in labels]
    fee = [1-p[i] if i<m else 1-p[i]-cdf((1-z[i])/3) for i in labels]
    assert all(0 <= fee[i] <= 1 and p[i] <= (1+A-fee[i])*z[i] for i in labels)

    def valid(graph,d):
        return all(j in d or sum(i not in d for i,c in graph if c==j)<=2 for j in cols)

    def weight(d):
        return sum(fee[i] for i in d)
    subsets = [{i for i in labels if bits >> i & 1} for bits in range(1 << (m+n))]
    d = min((s for s in subsets if valid(light,u | s)),key=weight)
    opt = min(weight(s) for s in subsets if valid(edges,s))
    assert weight(d) <= opt
    cuts = sorted({Q(0),Q(1)} | {z[i] for i in rows} |
                  {1-z[j] for j in cols} | {(1-z[j])/3 for j in cols})
    cost = 0
    for lo,hi in zip(cuts,cuts[1:]):
        s = (lo+hi)/2
        out = u | {i for i in rows if z[i]>=s or i in d}
        out.update(j for j in cols if z[j]>1-s or (j in d and 3*s>1-z[j]))
        assert valid(edges,out)
        cost += (cdf(hi)-cdf(lo))*len(out)
    assert cost <= len(u)+sum(p)+opt


if __name__ == '__main__':
    grid = [Q(i,3) for i in range(4)]
    for bits in range(16):
        g = {(i,4) for i in range(4) if bits >> i & 1}
        for z in product(grid,repeat=5):
            check(4,1,g,z,set())
    rng = Random(151)
    for _ in range(1500):
        g = {(i,j) for i in range(5) for j in range(5,8) if rng.randrange(5)}
        z = [Q(rng.randrange(101),100) for _ in range(8)]
        check(5,3,g,z,{i for i in range(8) if not rng.randrange(8)})
    print('Passed 16384 exhaustive and 1500 random graph/price checks.')
