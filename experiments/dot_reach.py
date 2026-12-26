"""Directed Hall tests after refitting one side. See DOT_REACH.md."""
from interval_factor import inverse
from rank_split import rank


def closure(U, arcs):
    reach = {a: {a} for a in U}
    for a,b in arcs:
        reach[a].add(b)
    for b in U:
        for a in U:
            if b in reach[a]:
                reach[a].update(reach[b])
    return reach


def check(X, Y, p, q, row, col, gx, new, I, r):
    U = X | Y
    P = closure(U, [(x,y) for y in Y for x in gx[y] & X] +
                [(y,x) for y in Y for x in X if p[y] < p[x]])
    Q = closure(U, [(y,x) for x in X for y in new[x]] +
                [(x,y) for x in X for y in Y if q[x] < q[y]])
    cross = [(u,z) for z in X for u in new[z] if col[u] != col[z] and z not in P[u]]
    routes = {x: {y for y in Y if row[x] == row[y] and
                  any(u in Q[y] and x in P[z] for u,z in cross)} for x in X}
    real = {x: {y for y in Y if row[x] == row[y] and col[x] == col[y]
                and p[x] < p[y] and q[y] < q[x]} for x in X}
    # Check the actual injection for a subset of each row.
    for c in {row[x] for x in X}:
        D = {x for x in X if row[x] == c and x % 2 == 0}
        if not D:
            continue
        E = {a for a in U if P[a] & D}
        T = {a for a in U if any(u in Q[a] and z in E for u,z in cross)}
        allowed = set().union(*(real[x] | routes[x] for x in D))
        pre, used = I.copy(), set()
        for x in sorted(X, key=lambda a: (a not in E, p[a])):
            if x in D:
                window = pre.copy()
                for y in sorted(Y, key=lambda a: (a not in T, q[a])):
                    window.add(y)
                    if r(window | {x}) == r(window):
                        assert y in allowed and y not in used
                        used.add(y)
                        break
            pre.add(x)
        assert len(used) == len(D)

    mate = {}
    def augment(x, seen):
        for y in real[x] | routes[x]:
            if y in seen:
                continue
            seen.add(y)
            if y not in mate or augment(mate[y], seen):
                mate[y] = x
                return True
        return False
    assert all(augment(x,set()) for x in X)


def star(m):
    # Coordinates in G. Last coordinate is g, last row h.
    n = m+1
    v = [(1 << (n+1))-1] + [1 << i for i in range(1,n)] + [(1 << (n+1))-2]
    old = inverse(v)
    assert all(old[i] % (1 << n) == 1 << i for i in range(n))
    Y = [a % (1 << n) for a in v[:-1]]
    assert inverse(Y) == Y
    # P scans X from zero to m. Q scans Y in order 0,m,...,1.
    order = [0] + list(range(m,0,-1))
    Y = [Y[i] for i in order]
    pre, dots = [], []
    for i in range(n):
        j = next(j for j in range(n)
                 if rank(pre+Y[:j+1]+[1 << i]) == rank(pre+Y[:j+1]))
        dots.append((i,order[j]))
        pre.append(1 << i)
    assert all(j == (i+1) % n for i,j in dots)
    print(n, 'pairs, all original dots cross, directed routes only from 0 to leaves')


if __name__ == '__main__':
    for m in (1, 5, 20, 64):
        star(m)
