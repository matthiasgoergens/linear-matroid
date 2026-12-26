"""Test TWO_HOP.md on binary matroids, including the actual dot pairs."""
from random import Random
from rank_split import rank
from dot_window import bill
from dot_reach import check
from conflict_scan import verify
from scan_credit import credit
from timed_paths import reserve


def greedy(universe, pos, initial, r):
    kept = initial.copy()
    for z in sorted(universe, key=pos.get):
        if r(kept | {z}) > r(kept):
            kept.add(z)
    return kept - initial


def trial(rng, d):
    G, H = set(range(d)), set(range(d, 2*d))
    ground = G | H
    v = [1 << i for i in range(d)]*2
    for _ in range(rng.randrange(1, 5*d)):
        i, j = rng.sample(sorted(H), 2)
        v[i] ^= v[j]

    def r(s):
        return rank(v[i] for i in s)

    def dual(s):
        return len(s) + r(ground-s) - d

    def support(b, x):
        assert len(b) == d and r(b) == d
        return {y for y in b if r(b - {y} | {x}) == d}

    gx = {y: support(G, y) for y in H}
    hy = {x: support(H, x) for x in G}

    def order(deps):
        pos = {}
        while len(pos) < 2*d:
            ready = [x for x in range(2*d) if x not in pos and
                     deps.get(x, set()) <= pos.keys()]
            pos[rng.choice(ready)] = len(pos)
        return pos

    p, q = order(gx), order(hy)
    exceptional = set(rng.sample(range(2*d), rng.randint(1, d//2)))
    first = G & exceptional
    refit = greedy(ground-exceptional, q, first, r)
    X, Y = G-first-refit, H & refit
    I, J = G-X, H-Y
    U, W = X | Y, I | J
    t = len(I)
    assert len(X) == len(Y) and len(J) == t <= len(exceptional)
    lam = r(W)+r(U)-d
    new = {x: support(I | Y, x) & Y for x in X}
    added = {(y, x) for x in X for y in new[x]-hy[x]}
    col = {z: z for z in U}
    row = col.copy()

    def link(part, x, y):
        a, b = part[x], part[y]
        for i in U:
            if part[i] == a:
                part[i] = b

    for x in X:
        for y in Y:
            if q[y] < q[x] and x in gx[y]:
                link(row, x, y)
            if p[x] < p[y] and y in hy[x]:
                link(col, x, y)

    dots = {}
    pre = I.copy()
    for x in sorted(X, key=p.get):
        window = pre.copy()
        for y in sorted(Y, key=q.get):
            window.add(y)
            if r(window | {x}) == r(window):
                dots[x] = y
                break
        pre.add(x)
    assert set(dots.values()) == Y
    assert all(row[x] == row[y] and p[x] < p[y] and q[y] < q[x]
               for x, y in dots.items())
    broken = {x for x, y in dots.items() if col[x] != col[y]}
    check(X, Y, p, q, row, col, gx, new, I, r)
    for S in (Y, {y for y in Y if y % 2}, {y for y in Y if y % 3}):
        verify(X, Y, I, J, row, col, p, q, r, greedy, S)
        credit(X, Y, I, J, row, col, p, q, r, greedy, S)
        reserve(X, Y, I, J, row, col, p, q, r, greedy, S)

    contacts = {(y,x) for y in Y for x in X if hy[x] & J and any(y in hy[i] for i in I)}
    assert added <= contacts
    assert len(broken) <= bill(X,Y,p,q,col,added) <= bill(X,Y,p,q,col,contacts)
    for pos in (p, q, {z: rng.random() for z in ground}):
        roots = X - greedy(X, pos, W, r)
        back = Y - greedy(Y, pos, W, dual)
        assert len(roots)+len(back) == lam
        hit_x = roots | {x for x in X for y in hy[x] & Y if gx[y] & roots}
        hit_y = back | {y for y in Y for x in X if y in hy[x] and any(x in gx[z] for z in back)}
        assert all(x in hit_x and y in hit_y for y, x in added)
        touched = {col[z] for z in hit_x | hit_y}
        assert all(col[x] in touched and col[dots[x]] in touched for x in broken)
    return len(added), len(broken), lam


if __name__ == '__main__':
    rng = Random(203)
    rows = [trial(rng, rng.randint(4, 14)) for _ in range(2500)]
    print(len(rows), 'tests. Totals for new edges, broken dots, connectivity:', *map(sum, zip(*rows)))
