"""Verify the dot, moving-basis and simultaneous-swap tests over GF(2)."""
from itertools import permutations
from random import Random
from interval_factor import indices, inverse
from rank_split import rank
import batch_span


def check(a, b, aux, p, q, rng=None, exhaustive=False):
    n = len(a)
    X = set(range(n))
    Y = set(range(n,2*n))
    P,Q = ({x:i for i,x in enumerate(t)} for t in (p,q))
    order = sorted(X,key=P.get)
    cols = list(range(2*n))
    for x in X:
        for j in indices(b[x]):
            if P[x]<P[n+j]:
                cols = [cols[x] if z==cols[n+j] else z for z in cols]
    assert all(P[x]<P[n+j] for j,v in enumerate(inverse(a)) for x in indices(v))
    assert all(Q[n+j]<Q[x] for x in X for j in indices(a[x]|b[x]))

    def up(m,T,x):
        vs = [m[t] if t<n else 1<<(t-n) for t in T]
        return rank(vs+[m[x]])>rank(vs)

    # Independently compute the first rank drop, and the support at the pivot.
    mixed = set(Y)
    lo,hi,partner = {},{},{}
    for x in order:
        prefix = set(p[:P[x]])
        T = prefix.copy()
        for y in q:
            if not up(a,T|{y},x):
                break
            T.add(y)
        assert y in Y & mixed
        partner[x] = y
        support = {z for z in mixed if up(a,mixed-{z},x)}
        assert y in support and all(Q[u]<Q[y] for u in (support&Y)-{y})
        lo[x] = prefix | ((support&Y)-{y})
        mixed.remove(y)
        hi[x] = prefix | {z for z in Y if up(a,mixed|{z},x)}
        assert lo[x]<=hi[x] and up(a,hi[x],x) and not up(a,lo[x]|{y},x)
        mixed.add(x)
    bad = [x for x in order if cols[x]!=cols[partner[x]]]
    through = {x:lo[x]|{x,partner[x]} for x in order}
    conflict = {(x,z) for x in order for z in order if P[x]<P[z] and not through[x]<=hi[z]}
    classes = []
    for x in bad:
        for c in classes:
            if not any((z,x) in conflict for z in c):
                c.append(x)
                break
        else:
            classes.append([x])
    if exhaustive:
        classes = [[bad[j] for j in indices(i)] for i in range(1<<len(bad))]
    for c in classes:
        W = set()
        for x in c:
            y = partner[x]
            if not W<=hi[x]:
                assert exhaustive
                break
            T = W | lo[x]
            assert up(a,T,x) and not up(a,T|{y},x)
            assert up(b,T,x)==up(b,T|{y},x)
            W = T|{x,y}
        else:
            assert len(c)<=2*rank(aux)
    return bad,conflict,classes


def path(h):
    n = 2*h
    a = [(1<<i) ^ (3<<(2*(i//2+1)) if i//2+1<h else 0) for i in range(n)]
    assert inverse(a)==a
    p = [0,1]
    q = [2*n-2,2*n-1]
    for i in range(2,n,2):
        p.extend([i,i+1,n+i-2,n+i-1])
        q.extend([2*n-i-2,2*n-i-1,n-i,n-i+1])
    p.extend([2*n-2,2*n-1])
    q.extend([0,1])
    b = [v if i%6 else 0 for i,v in enumerate(a)]
    bad,conflict,classes = check(a,b,[v^u for v,u in zip(a,b)],p,q)
    assert bad==list(range(0,n,6)) and len(classes)==1
    assert conflict=={(i,j) for i in range(n) for j in range(n) if 1<=j//2-i//2<=2}


if __name__=='__main__':
    batch_span.check = check
    rng=Random(541)
    for _ in range(1000):
        batch_span.trial(rng)
    for h in (3,8,17,32):
        path(h)
    trials=0
    for a in permutations(range(1,8),3):
        if rank(a)<3:
            continue
        for p in permutations(range(3)):
            for q in permutations(range(3,6)):
                check(a,[0]*3,a,list(p)+[3,4,5],list(q)+[0,1,2],exhaustive=True)
                trials+=1
    print(trials,'ordered binary instances, 1000 random instances and 4 paths passed')
