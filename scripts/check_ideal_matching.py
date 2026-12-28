"""uv run --with scipy scripts/check_ideal_matching.py
Find perfect matching laws numerically and check them with rational arithmetic.
"""
from fractions import Fraction
from itertools import combinations
from random import Random
from scipy.optimize import linprog


def matchings(items, edges):
    if not items:
        yield []
        return
    i = min(items)
    for j in sorted(items - {i}):
        if (i, j) in edges:
            for rest in matchings(items - {i, j}, edges):
                yield [(i, j)] + rest


def graphic(edges):
    n = max(max(e) for e in edges) + 1
    def rank(s):
        labels = list(range(n))
        for i in s:
            a, b = map(labels.__getitem__, edges[i])
            labels = [a if x == b else x for x in labels]
        return n-len(set(labels))
    return rank


def check(rank, p, q, bare=False):
    def scan(order):
        s = set()
        for x in order:
            if rank(s | {x}) > len(s):
                s.add(x)
        return s
    b, c = scan(p), scan(q)
    z = b ^ c
    if not z:
        return 0
    rel = set() if bare else {(x,y) for x in p for y in p
                             if p.index(x)<p.index(y) and q.index(x)<q.index(y)}
    edges = {(i,j) for i,j in combinations(sorted(z),2)
             if (i,j) not in rel and (j,i) not in rel}
    ms = list(matchings(z, edges))
    assert ms
    rows = []
    for bits in range(1 << len(p)):
        a = {x for x in p if bits >> x & 1}
        if any(y in a and x not in a for x,y in rel):
            continue
        s = 2*rank(a) - len(b & a) - len(c & a)
        rows.append([sum((x in a) != (y in a) for x,y in m) for m in ms] + [-s])
    lp = linprog([0]*len(ms)+[1], A_ub=rows, b_ub=[0]*len(rows),
                 A_eq=[[1]*len(ms)+[0]], b_eq=[1])
    assert lp.success
    w = [Fraction(float(x)).limit_denominator(100000) for x in lp.x]
    assert sum(w[:-1]) == 1 and min(w) >= 0 and w[-1] <= 2
    assert all(sum(x*y for x,y in zip(row,w)) <= 0 for row in rows)
    return w[-1]


if __name__ == '__main__':
    k4 = graphic(list(combinations(range(4), 2)))
    assert check(k4, [0,3,5,1,2,4], [1,2,4,0,3,5], True) == Fraction(3,2)
    rng = Random(7311)
    for n in [6, 8, 10]:
        factors = []
        for i in range(60):
            rank = graphic(rng.sample(list(combinations(range(n//2+1),2)), n))
            p = rng.sample(range(n), n)
            q = rng.sample(range(n), n)
            factors.append(check(rank,p,q,i%3 == 0))
        print(n, 'edges,', len(factors), 'order pairs, max factor', max(factors))
