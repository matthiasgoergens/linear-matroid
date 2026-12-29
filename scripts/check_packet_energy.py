"""Exact GF(2) prefix checks, including a complete small split traversal."""
from itertools import product
from fractions import Fraction
from check_refinement_history import scan


def matrix(m):
    if m == 1:
        return [1]
    return [w for v in matrix(m//2) for w in (v, v ^ (v << (m//2)))]


def orders(xs):
    if len(xs) == 1:
        yield xs
        return
    for bits in product(range(2), repeat=len(xs)//2):
        a = [xs[2*i+b] for i,b in enumerate(bits)]
        b = [xs[2*i+1-b] for i,b in enumerate(bits)]
        for low in orders(a):
            for high in orders(b):
                yield low+high


def prefix_test(m):
    cols = matrix(m)
    count = 0
    for pi in orders(list(range(m))):
        count += 1
        for k in range(m+1):
            cut = [v & ((1 << k)-1) for v in cols]
            assert scan(cut,pi,0,m) == set(pi[:k])
    print(f'{m=}, {count} paired orders, all prefix ranks passed')


def thresholds(m):
    half = m//2
    while half:
        yield from range(half,m,2*half)
        half //= 2


def construction(k, m):
    h = m-1
    count = k**h
    depth = k.bit_length()-1
    levels = [[] for _ in range(depth*h)]
    for j,r in enumerate(thresholds(m)):
        gap = k**(h-j-1)
        for prefix in range(k**j):
            if any(prefix//k**i % k in (0,k-1) for i in range(j)):
                continue
            for suffix in range(gap):
                for d in range(1,k):
                    i = (prefix*k+d)*gap+suffix
                    level = (j+1)*depth-(d & -d).bit_length()
                    levels[level].append((i-gap,i,m-r))
    quotas = [[m]*count]
    steps = []
    for level in levels:
        q = quotas[-1].copy()
        step = []
        for x,y,t in level:
            for _ in range(t):
                q[y] -= 1
                step.append((2*m*x+q[x],2*m*y+q[y]))
                q[x] += 1
        quotas.append(q)
        steps.append(step)
    cols = [1 << i if i%(2*m)<quotas[-1][i//(2*m)] else 0
            for i in range(2*m*count)]
    for step in reversed(steps):
        for x,y in step:
            cols[y] ^= cols[x]
    mixed = []
    for lo in range(0,len(cols),m):
        for v in matrix(m):
            w = 0
            for i in range(m):
                if (v >> i) & 1:
                    w ^= cols[lo+i]
            mixed.append(w)
    return mixed,quotas


def verify(k,m):
    cols,qs = construction(k,m)
    n = len(cols)
    perms = list(orders(list(range(m))))
    for j in range(len(qs)):
        width = n >> j
        for start in range(0,n,width):
            for pi in perms:
                order = [p+i for p in range(start+width-2*m,start-1,-2*m)
                         for i in pi+[2*m-1-t for t in pi[::-1]]]
                expected = {x for i,x in enumerate(order) if i%(2*m)<qs[j][x//(2*m)]}
                assert scan(cols,order,start,start+width) == expected
    print(f'{k=}, {m=}, {n=}, all {len(qs)} quota frontiers passed')


def jumps(m):
    perms = list(orders(list(range(m))))
    energy = Fraction(0)
    cuts = list(thresholds(m))
    for j,threshold in enumerate(cuts):
        cells = {}
        for pi in perms:
            key = tuple(frozenset(pi[:r]) for r in cuts[:j])
            cells.setdefault(key,[]).append(pi)
        for cell in cells.values():
            for i in range(m):
                p = Fraction(sum(i in pi[:threshold] for pi in cell),len(cell))
                energy += p*(1-p)*Fraction(len(cell),len(perms))
    assert 4*energy == m*(m.bit_length()-1)
    print(f'{m=}, variance earned per surviving packet = {energy}')


if __name__ == '__main__':
    for m in [2,4,8]:
        prefix_test(m)
        jumps(m)
    verify(4,4)
    verify(8,2)
