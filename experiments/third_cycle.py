"""Exact checks for notes/exchanges/THIRD_CYCLE.md. Only Python's standard library."""
from fractions import Fraction as F
from itertools import combinations

A = [[int(c) for c in word] for word in
     "000111 000011 011100 101001 101000 010100".split()]
B = [[0, 0, -1, 0, 1, 1], [-1, 1, 0, 0, 0, 1], [0, 0, 1, 0, 0, -1],
     [1, -1, 0, 0, 0, 0], [0, 1, 0, -1, 1, 0], [0, 0, 0, 1, -1, 0]]
P = [0, 1, 10, 2, 3, 11, 4, 6, 8, 5, 7, 9]
Q = [6, 7, 8, 2, 5, 9, 0, 10, 1, 11, 3, 4]


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def inverse(a):
    n = len(a)
    z = [list(map(F, x+y)) for x, y in zip(a, identity(n))]
    for i in range(n):
        j = next(j for j in range(i, n) if z[j][i])
        z[i], z[j] = z[j], z[i]
        z[i] = [x/z[i][i] for x in z[i]]
        for j in range(n):
            if i != j and z[j][i]:
                z[j] = [x-z[j][i]*y for x, y in zip(z[j], z[i])]
    return [r[n:] for r in z]


def tensor(a, t):
    return [[s*v for s in r for v in u] for r in a for u in t]


def components(edges, order):
    c = list(range(len(order)))
    pos = {x: i for i, x in enumerate(order)}
    for a, b in edges:
        if pos[b] < pos[a]:
            c = [c[a] if x == c[b] else x for x in c]
    return c


def check(m):
    t = [[F(1, 1+i+j) for j in range(m)] for i in range(m)]
    h = inverse(t)
    for a in (t, h):
        for k in range(1, m+1):
            for I in combinations(range(m), k):
                for J in combinations(range(m), k):
                    inverse([[a[i][j] for j in J] for i in I])
    f = tensor(A, t)
    g = tensor(B, h)
    n = 6*m
    assert mul(f, g) == identity(n)
    if m > 1:
        u = [[int(i < m//2)] for i in range(n)]
        v = [[int(3*m <= j < 4*m) for j in range(n)]]
        full = [r+s for r, s in zip(f, mul(f, u))]
        vf = mul(v, f)
        full.append(vf[0]+[1+mul(vf, u)[0][0]])
        g = [[a+b for a, b in zip(r, s)] for r, s in zip(g, mul(u, v))]
        assert [r[:-1] for r in inverse(full)[:-1]] == g
        assert all(f[i][j] for i in range(4*m, 5*m) for j in range(m//2))
        assert all(not f[i][j] for i in range(4*m, 5*m) for j in range(m//2, n)
                   if g[j][3*m])
    p, q = [[m*i+j for i in order for j in range(m)] for order in (P, Q)]
    a = {(i, n+j) for i in range(n) for j in range(n) if f[i][j]}
    b = {(n+j, i) for i in range(n) for j in range(n) if g[j][i]}
    assert all(p.index(i) < p.index(j) for i, j in a)
    assert all(q.index(j) < q.index(i) for j, i in b)
    row, col = components(a, q), components(b, p)
    for i, j in [(0, 10), (5, 9)]:
        assert all((x, y) in a and row[x] != row[y]
                   for x in range(m*i, m*i+m) for y in range(m*j, m*j+m))
    for j, i in [(10, 3), (6, 5)]:
        assert all((y, x) in b and col[x] != col[y]
                   for x in range(m*i, m*i+m) for y in range(m*j, m*j+m))
    for i, j in enumerate([3, 4, 2, 5, 0, 1]):
        assert all((x, y) in a and (y, x) in b
                   for x in range(m*i, m*i+m) for y in range(n+m*j, n+m*j+m))
    print(f"m={m}: inverse, minors, optima, forced cycle and perfect matching checked")


if __name__ == "__main__":
    for size in (1, 2, 4, 6):
        check(size)
