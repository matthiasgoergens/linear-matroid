"""Check SCAN_CREDIT.md, including both full bases before removing six labels."""
from interval_factor import inverse, indices
from rank_split import rank
from itertools import combinations


def credit(X,Y,I,J,row,col,p,q,r,greedy,S):
    U, K = X | Y, Y-S
    N = {x for x in X if any(row[x] == row[y] and col[x] == col[y]
                              and p[x] < p[y] and q[y] < q[x] for y in S)}
    def promote(T):
        return greedy(U, {a:(a not in T,p[a]) for a in U}, J, r)
    W = X & promote(K)
    w = r(U)-len(X)
    assert len(S) <= len(W)+w
    forbidden, tests = set(), []
    for x in sorted(W,key=p.get,reverse=True):
        basis = promote({y for y in Y if y not in S or col[y] != col[x]})
        assert x in basis
        F = {z for z in U-basis if r(J | (basis-{x}) | {z}) == len(J)+len(Y)}
        assert all(p[x] < p[z] for z in F)
        forbidden.update(F | {x})
        T = U-forbidden
        assert K <= T and r(T | J | {x}) > r(T | J)
        tests.append((T,x))
    Z = I | N
    C = {x for T,x in tests if r(T | Z | {x}) > r(T | Z)}
    assert r(K | Z | C)-r(K | Z) == len(C)
    assert all(r(T | Z | C | {x}) == r(T | Z | C) for T,x in tests)
    assert len(W) <= w + r(K | Z)-r(K | I) + len(C)
    assert len(S) <= len(N)+2*w+len(C)
    return W,N,C


def family(m):
    from two_hop import greedy
    n = 2*m+2
    a,b = list(range(m)),list(range(m,2*m))
    p0,q0 = n-2,n-1
    c,d = [n+i for i in a],[n+i for i in b]
    e,f = n+p0,n+q0
    X,Y = set(range(n)),set(range(n,2*n))
    I,J = set(range(2*n,2*n+3)),set(range(2*n+3,2*n+6))
    # Coordinates in H = Y + J.
    v = {z:1 << i for i,z in enumerate(sorted(Y | J))}
    csum,dsum = sum(v[z] for z in c),sum(v[z] for z in d)
    h0,h1,h2 = (v[z] for z in sorted(J))
    for g,t in zip(sorted(I), [h0 ^ csum ^ v[e], h1 ^ v[f], h2 ^ v[f] ^ dsum]):
        v[g] = t
    v[p0],v[q0] = csum ^ h0,h2
    for i in range(m):
        v[b[i]] = v[d[i]] ^ v[f] ^ h1
        v[a[i]] = v[c[i]] ^ v[p0] ^ v[b[i]]
    def r(T):
        return rank(v[z] for z in T)
    G,H = sorted(X | I),sorted(Y | J)
    p = {z:i for i,z in enumerate(sorted(I)+a+b+[p0,q0]+c+d+[e,f]+sorted(J))}
    q = {z:i for i,z in enumerate(sorted(J)+d+[f,e]+b+c+[p0,q0]+a+sorted(I))}
    inv = inverse([v[z] for z in G])
    assert all(p[G[i]] < p[y] for y,t in zip(H,inv) for i in indices(t))
    assert all(q[H[i]] < q[x] for x in G for i in indices(v[x]))
    U = X | Y
    assert greedy(U,q,I,r) == Y and r(U) == n+3
    def components(edges):
        comp = {z:z for z in U}
        for x,y in edges:
            if x in U and y in U:
                u,t = comp[x],comp[y]
                for z in U:
                    if comp[z] == t:
                        comp[z] = u
        return comp
    row = components((G[i],y) for y,t in zip(H,inv) for i in indices(t) if q[y] < q[G[i]])
    col = components((x,H[i]) for x in G for i in indices(v[x]) if p[x] < p[H[i]])
    edges = {(x,y) for x in X for y in Y if row[x] == row[y] and col[x] == col[y]
             and p[x] < p[y] and q[y] < q[x]}
    assert edges == {(x,y) for x in a+[p0] for y in c} | {(x,y) for x in b for y in d+[f]}
    S = set(d+[e,f])
    if m <= 5:
        tight = [set(s) for j in range(n+1) for s in combinations(sorted(Y),j)
                 if j-len({x for x,y in edges if y in s}) >= 2]
        assert tight == [S]
    W,N,C = credit(X,Y,I,J,row,col,p,q,r,greedy,S)
    assert W == set(a) and N == set(b) and not C
    basis = greedy(U-set(d+[f]),q,I,r)
    win = greedy(U,{t:(t not in c+[e],p[t]) for t in U},J,r)
    for x,z in zip(a,b):
        assert x not in basis and z in basis
        assert r(I | (basis-{z}) | {x}) == n+3
        assert r(J | (win-{x}) | {z}) == n+3
    assert r(I | set(c+b))-r(I | set(c)) == m
    print(m, 'forced blockers, deficiency 2, extra rank',len(C))


if __name__ == '__main__':
    for m in (2,3,4,5,12,32):
        family(m)
