"""Exercise the shell lift and the flipped-nullity identity on small binary matrices."""
from itertools import combinations, product
from math import comb
from check_boundary import greedy
from check_split_sample import subsets


def best(b):
    I = [1<<i for i in range(b)]
    choices = 0
    for A in product(range(1,1<<b),repeat=b):
        if len(greedy(A,(),range(b)))<b:
            continue
        cols = I+list(A)
        m = sum(len(greedy(cols,(),s))==b for s in combinations(range(2*b),b))
        if m>choices:
            choices,child = m,A
    assert 4*choices>=comb(2*b,b)
    return child,choices


def lift(A):
    b = len(A)
    directions = [(1,2),(2,1)]
    W = 4*b+5
    cells = list(product(range(W),repeat=2))
    labels = list(product(range(b),cells))
    def shift(x,k,v):
        return tuple(a+k*d for a,d in zip(x,v))
    def move(v,i,x,j):
        return j,shift(x,b+j-i,v)
    support = {a:{a} for a in labels}
    for i,x in labels:
        for j,col in enumerate(A):
            if col>>i&1:
                for v in directions:
                    y = move(v,i,x,j)
                    if y in support:
                        support[y].add((i,x))
    seen = set()
    blocks = 0
    for v in directions:
        def score(x):
            return sum(a*d for a,d in zip(x,v))
        groups = [x for x in cells if max(shift(x,2*b-1,v))<W]
        def rows(x):
            return [(i,shift(x,i,v)) for i in range(b)]
        def cols(x):
            return [(j,shift(x,b+j,v)) for j in range(b)]
        earlier = set(labels)-{u for x in groups for u in rows(x)}
        for x in sorted(groups,key=score,reverse=True):
            r,c = rows(x),cols(x)
            for j,y in enumerate(c):
                assert support[y]-earlier == {r[i] for i in range(b) if A[j]>>i&1}
            earlier.update(r)
            for pair in combinations([(0,u) for u in r]+[(1,u) for u in c],2):
                assert pair not in seen
                seen.add(pair)
            blocks += 1
    return blocks


def masks(A):
    b = len(A)
    cols = [1<<i for i in range(b)]+list(A)
    E = frozenset(range(2*b))
    r = {s:len(greedy(cols,(),s)) for s in subsets(E)}
    tests = 0
    for X in r:
        for G in r:
            if len(G)!=b or r[G]!=b:
                continue
            U,V = X-G,G-X
            left = len(U)-(len(U)+r[X-U]-r[X])
            right = len(V)-(r[X|V]-r[X])
            assert left+right==2*(r[X]-len(X&G))
            tests += 1
    return tests


if __name__=='__main__':
    for b in (2,3,4):
        A,m = best(b)
        print(b,m,'bases,',lift(A),'isolated blocks,',masks(A),'split identities')
