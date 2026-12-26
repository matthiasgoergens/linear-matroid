"""Check the column bill on a dense binary family and random refits."""
from interval_factor import inverse, indices


def bill(X, Y, p, q, col, edges):
    L, R = set(), set()
    for b, z in edges:
        if col[b] == col[z] or p[b] < p[z]:
            continue
        incident = {col[b], col[z]}
        L.update(x for x in X if col[x] in incident and p[z] <= p[x] <= p[b])
        R.update(y for y in Y if col[y] in incident and q[y] <= q[b])
    return sum(min(sum(col[x] == c for x in L) +
                   sum(col[y] == c for y in Y) - sum(col[x] == c for x in X),
                   sum(col[y] == c for y in R)) for c in set(col.values()))


def dense(m):
    # Row coordinates. The last row is h, the last column g.
    n = 2*m + 1
    a, b, c = list(range(m)), m, list(range(m+1, n))
    F = [1 << i for i in range(n)]
    F[b] |= (1 << m)-1
    for i in c:
        F[i] |= 1 << b
    M = F + [(1 << n) | ((1 << m)-1)]
    M[b] |= 1 << n
    B = inverse(M)
    X, Y = set(range(n)), set(range(n, 2*n))
    def right(seq):
        return [n+i for i in seq]
    p = {x:i for i,x in enumerate(a+[b,n+b]+c+right(a+c))}
    q = {x:i for i,x in enumerate(right(a)+a+[n+b,b]+right(c)+c)}
    col = {x:x % n for x in X | Y}
    G = {(i,n+j) for j,row in enumerate(F) for i in indices(row)}
    H = {(n+j,i) for i,row in enumerate(B[:-1]) for j in indices(row) if j < n}
    new = {(n+j,i) for i,row in enumerate(inverse(F)) for j in indices(row)}
    assert all(p[x] < p[y] for x,y in G)
    assert all(q[y] < q[x] for y,x in H | new)
    assert {(x,y) for x,y in G if q[y] < q[x]} == {(x,n+x) for x in X}
    assert {(x,y) for y,x in H if p[x] < p[y]} == {(x,n+x) for x in X}
    assert new-H == {(n+i,j) for i in a for j in [b]+c}
    assert all(p[x] < p[y] for y,x in new-H)
    assert bill(X,Y,p,q,col,new-H) == 0
    print(m, 'pairs', n, 'extra', len(new-H), 'bill', 0)


if __name__ == '__main__':
    for size in (1, 4, 16, 64):
        dense(size)
