"""Enumerate every prefix basis on the obstruction in SURPLUS_TEST.md."""
from itertools import combinations
from math import comb
from interval_factor import inverse, indices
from rank_split import rank


def check(m):
    h, s = 1 << (3*m+1), 1 << (3*m)
    vec = {'h': h, 's': s, 'g': h ^ 2}
    p, q = ['h'], ['g']
    prev = 0
    E, Z, U, T = [], [], [], []
    for i in range(m):
        u, z, v, e, b, x = [k+str(i) for k in 'uzvebx']
        a = 1 << (3*i)
        prev ^= a ^ (2*a)
        vec.update({u: a, z: 2*a, v: 4*a, e: prev, b: a, x: 6*a})
        E.append(e)
        Z.append(z)
        U.extend([u, v])
        T.extend([x, b])
        p.extend([x, b, u, e, z, v])
        q.extend([u, z, e, v])
    vec['a'] = s ^ prev ^ h
    U.append('s')
    T.append('a')
    p.extend(['a', 's', 'g'])
    q.extend(['s', 'a'] + T[:-1] + ['h'])
    X, Y = E+T, Z+U

    def greedy(order):
        out = []
        for x in order:
            if rank([vec[y] for y in out+[x]]) > len(out):
                out.append(x)
        return set(out)

    assert greedy(p) == set(X+['h'])
    assert greedy(q) == set(Y+['g'])
    assert greedy([x for x in p if x in E+Y]) == set(E+U)
    assert greedy([x for x in q if x in X+Y]) == set(Y+['a'])

    def coords(base):
        inv = inverse([vec[y] for y in base])
        def support(x):
            bits = 0
            for j in indices(vec[x]):
                bits ^= inv[j]
            return [base[j] for j in indices(bits)]
        return support

    at_y = coords(Y+['g'])
    col = {x: x for x in X+Y}
    for x in X:
        for y in at_y(x):
            if y in Y and p.index(x) < p.index(y):
                col = {k: col[y] if c == col[x] else c for k, c in col.items()}
    legal = []
    for c in combinations(E+Z, m):
        base = list(c)+U+['g']
        if rank([vec[y] for y in base]) < len(base):
            continue
        at_c = coords(base)
        if all(col[x] == col[y] or p.index(y) < p.index(x)
               for x in T for y in at_c(x) if y in U):
            legal.append(c)
    assert legal == [tuple(Z)]
    assert rank([vec[y] for y in E+Z]) == 2*m
    print(f'{m=:2d}   contractions={comb(2*m, m):5d}   legal=1   cost={m}')


if __name__ == '__main__':
    for size in range(1, 9):
        check(size)
