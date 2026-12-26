"""Full binary counterexample to vertex-disjoint timed escapes."""
from interval_factor import inverse, indices
from rank_split import rank
from multi_reserve import check


def example():
    from two_hop import greedy
    X, Y = set('pxyab'), set('ghdfe')
    U = X | Y
    I, J = set('01234'), set('56789')
    H, G = sorted(Y | J), sorted(X | I)
    v = {z:1 << i for i,z in enumerate(H)}

    def vector(s):
        return sum(v[z] for z in s)

    A = dict(p='g', x='df', y='hde', a='hd', b='h')
    B = dict(p='gh', x='d', y='h', a='g', b='g')
    for z,i,j in zip('pxyab',sorted(I),sorted(J)):
        v[z] = vector(B[z]+j)
        v[i] = v[z] ^ vector(A[z])

    def r(T):
        return rank(v[z] for z in T)

    p = {z:i for i,z in enumerate('01234pxygabhdfe56789')}
    q = {z:i for i,z in enumerate('56789hgpbdafxey01234')}
    assert greedy(U|I|J,p,set(),r) == set(G)
    assert greedy(U|I|J,q,set(),r) == set(H)
    assert greedy(U,q,I,r) == Y
    inv = inverse([v[z] for z in G])

    def partition(edges):
        c = {a:a for a in U}
        for a,b in edges:
            u,t = c[a],c[b]
            for z in U:
                if c[z] == t:
                    c[z] = u
        return c
    row = partition((G[i],y) for y,t in zip(H,inv) if y in Y
                    for i in indices(t) if G[i] in X and q[y]<q[G[i]])
    col = partition((x,H[i]) for x in X for i in indices(v[x])
                    if H[i] in Y and p[x]<p[H[i]])
    S = Y.copy()
    N = {x for x in X if any(row[x] == row[y] and col[x] == col[y]
                              and p[x]<p[y] and q[y]<q[x] for y in S)}
    assert N == {'p'}

    def promote(T):
        return greedy(U,{a:(a not in T,p[a]) for a in U},J,r)

    W = X & promote(Y-S)
    assert W == set('pxy')
    blocked, live = set(), {}
    for x in sorted(W,key=p.get,reverse=True):
        basis = promote({y for y in Y if y not in S or col[y]!=col[x]})
        assert x in basis
        F = {z for z in U-basis if r(J | (basis-{x}) | {z}) == len(G)}
        blocked |= F | {x}
        T = (U-blocked) | N | I
        if r(T | {x}) > r(T):
            live[x] = U-T
    assert live == {'x':set('xyabhdg'),'y':set('yabhg')}
    L = {}
    for x in X-N:
        basis = greedy(U-{y for y in S if row[y]!=row[x]},q,I,r)
        assert x not in basis
        L[x] = {z for z in basis if r(I | (basis-{z}) | {x}) == len(G)}
    assert L == {x:set(t) for x,t in dict(x='abf',y='ae',a='bd',b='h').items()}

    def walk(z,allowed):
        if z not in allowed:
            return set()
        if z in S:
            return {z}
        return {z+t for u in L[z] for t in walk(u,allowed)}
    paths = {x:walk(x,allowed) for x,allowed in live.items()}
    assert paths == {'x':{'xad','xbh','xabh'},'y':{'yabh'}}
    assert all(set(s)&set(t) for s in paths['x'] for t in paths['y'])
    assert all({s[1],s[-1]} & {t[1],t[-1]} for s in paths["x"] for t in paths["y"])
    check([(z,(U-live[z]) | I) for z in ("y","x")],I | N,X-N,L,r)
    print({k:sorted(t) for k,t in paths.items()})


if __name__ == '__main__':
    example()


def reserve(X,Y,I,J,row,col,p,q,r,greedy,S):
    """Order SCCs, then book first steps or endpoints in reverse order."""
    from dot_reach import closure
    U, K = X | Y, Y-S
    N = {x for x in X if any(row[x] == row[y] and col[x] == col[y]
                              and p[x] < p[y] and q[y] < q[x] for y in S)}
    D = X-N
    def promote(T):
        return greedy(U,{a:(a not in T,p[a]) for a in U},J,r)
    W = X & promote(K)
    L, F = {}, {}
    for x in D:
        basis = greedy(U-{y for y in S if row[y] != row[x]},q,I,r)
        assert x not in basis
        L[x] = {z for z in basis if r(I | (basis-{z}) | {x}) == len(I)+len(Y)}
    for x in W:
        basis = promote({y for y in Y if y not in S or col[y] != col[x]})
        F[x] = {z for z in U-basis if r(J | (basis-{x}) | {z}) == len(J)+len(Y)}
    arcs = {(j,x) for j in W for x in W if j != x and
            (x in F[j] or L.get(x,set()) & (F[j] | {j}))}
    reach = closure(W,arcs)
    part = {x:frozenset(j for j in W if j in reach[x] and x in reach[j]) for x in W}
    # Strict reachability between components strictly decreases reachable size.
    order = sorted(W,key=lambda x:(-len(reach[x]),min(part[x]),p[x]))
    Z = I | N
    tests, blocked, pool = [],set(),set()
    for x in reversed(order):
        assert x not in blocked
        blocked |= F[x] | {x}
        T = (U-blocked) | Z
        if r(T | {x}) > r(T):
            tests.append((x,T))
        for j in part[x]:
            pool |= (F[j] | {j}) & L.get(x,set()) & (D | S)
    check(tests,K | Z,D,L,r)
    for first in (True,False):
        booked = set()
        for x,T in tests:
            pre = T | booked
            assert r(pre | {x}) > r(pre)
            path = [x]
            while path[-1] in D:
                z = min(z for z in L[path[-1]] if r(pre | {z}) > r(pre))
                assert q[z] < q[path[-1]]
                path.append(z)
            assert path[-1] in S and path[1] in pool
            if len(part[x]) == 1:
                assert path[1] in D-W
            booked.add(path[1] if first else path[-1])
        assert r(K | Z | booked)-r(K | Z) == len(tests)
    assert len(tests) <= r(K | Z | pool)-r(K | Z)
    assert len(S)-len(N) <= 2*(r(U)-len(Y))+len(tests)
    return len(tests)
