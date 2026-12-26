"""Finite-field checks for SLOT_BARRIER.md. Run as python3 experiments/slot_barrier.py."""
from itertools import combinations
from random import Random

from two_slots import allowed_pairs, slots, transpose

P = 1000000007
rng = Random(42)


def mat(n, m, f):
    return [[f(i, j) % P for j in range(m)] for i in range(n)]


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) % P for col in cols] for row in a]


def add(a, b, sign=1):
    return mat(len(a), len(a[0]), lambda i, j: a[i][j] + sign*b[i][j])


def identity(n):
    return mat(n, n, lambda i, j: int(i == j))


def join(a, b, c, d):
    return [x+y for x, y in zip(a+c, b+d)]


def reduce_rows(a):
    a = [r[:] for r in a]
    pivots = []
    for j in range(len(a[0])):
        k = len(pivots)
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        a[k] = [v*pow(a[k][j], -1, P) % P for v in a[k]]
        for i in range(len(a)):
            if i != k:
                a[i] = [(x-a[i][j]*y) % P for x, y in zip(a[i], a[k])]
        pivots.append(j)
    return a, pivots


def inv(a):
    n = len(a)
    r, piv = reduce_rows([x+y for x, y in zip(a, identity(n))])
    assert piv == list(range(n))
    return [row[n:] for row in r]


def check(m):
    n = 4*m
    r = 2*n
    # a,b,c,d and alpha,beta,v,u, in that order
    allowed = {(0, 0), (1, 0), (1, 1), (2, 0), (2, 2), (3, 1), (3, 3)}
    f = mat(n, n, lambda i, j: rng.randrange(1, P) if (i//m, j//m) in allowed else 0)
    g = inv(f)
    for i in range(m):
        for j in range(m):
            g[i][m+j] = g[m+i][2*m+j] = 1
            if j < m//2:
                g[i][3*m+j] = 1
    z = mat(n, n, lambda i, j: 0)
    base_a = join(g, z, z, f)
    base_b = join(f, z, z, g)

    def factor(parity):
        return mat(r, r, lambda i, j: rng.randrange(1, P)
                   if i//m == j//m or (i//m == j//m+1 and i//m % 2 == parity) else 0)

    bridge = mul(factor(0), factor(1))
    enter = mat(r, r, lambda i, j: rng.randrange(1, P) if i < m else 0)
    leave = mat(r, r, lambda i, j: rng.randrange(1, P) if j >= r-m else 0)
    a = join(base_a, leave, enter, bridge)
    bi = inv(bridge)
    zero = mat(r, r, lambda i, j: 0)
    west, east = mul(bi, enter), mul(leave, bi)
    b = join(base_b, add(zero, mul(base_b, east), -1),
             add(zero, mul(west, base_b), -1), add(bi, mul(mul(west, base_b), east)))
    r *= 2
    delta = add(b, inv(a), -1)
    reduced, piv = reduce_rows(delta)
    k = len(piv)
    assert k <= 4
    l = [[row[j] for j in piv] for row in delta]
    h = reduced[:k]
    assert mul(l, h) == delta
    al = mul(a, l)
    extended = join(a, al, mul(h, a), add(identity(k), mul(h, al)))
    assert [row[:r] for row in inv(extended)[:r]] == b

    # All square minors of each block used in the cut argument.
    arcs = {(i, 16+i) for i in range(16)} | {(16+i, i) for i in range(16)}
    arcs |= {(i, 24) for i in range(8)} | {(15, 16+i) for i in range(8)}
    arcs |= {(i, 17+i) for i in range(8, 15)}
    for start in range(32):
        reach = {start}
        for _ in range(31):
            reach |= {j for i, j in arcs if i in reach}
        assert len(reach) == 32
    for src, dst in arcs:
        table = a if src < 16 else b
        for size in range(1, m+1):
            for rows in combinations(range(m), size):
                for cols in combinations(range(m), size):
                    sub = [[table[dst%16*m+i][src%16*m+j] for j in cols] for i in rows]
                    assert len(reduce_rows(sub)[1]) == size
    A = {(j, r+i) for i in range(r) for j in range(r) if a[i][j]}
    B = {(i, r+j) for i in range(r) for j in range(r) if b[i][j]}

    def groups(*ids):
        return [i*m+j for i in ids for j in range(m)]

    # z_4..8, w_6..8 before the core in P. In Q take w_2..8, z_8 first.
    p = groups(11,12,13,14,15,29,30,31,
               2,1,0,17,3,16,18,19, 4,20,6,22,5,21,7,23, 8,9,10,24,25,26,27,28)
    q = groups(25,26,27,28,29,30,31,15,
               16,0,18,2,17,1,19,3, 22,21,20,5,23,4,6,7, 24,8,9,10,11,12,13,14)
    good = allowed_pairs(r, A, B, p, q)
    D, S = set(groups(4,5,2,3,*range(8,16))), set(groups(22,23,16,17))
    assert not any(x in D and y in S for x, y in good)
    assert all((i*m+j, (16+i)*m+j) in good for i in range(16) for j in range(m))
    for shore, other, first, second, sample, labels in [
            (0, 16, A, B, S, (4, 5, 23, 22)),
            (16, 0, transpose(B), transpose(A), D, (16, 17, 3, 2))]:
        order = groups(*range(shore, shore+16))
        for _ in range(20):
            rng.shuffle(order)
            predicted = slots(order, groups(*range(other, other+16)), first, second, sample)
            for j in range(m//2):
                x, y, u, v = [i*m+j for i in labels]
                assert (x, u) in predicted or (y, v) in predicted
    print(f'm={m}, exceptions={2*k}, checked {len(arcs)} dense blocks')


if __name__ == '__main__':
    for m in (2, 4, 6):
        check(m)
