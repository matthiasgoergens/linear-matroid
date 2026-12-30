"""Exact local checks of the matrix translation lift without materialising the box."""
from collections import Counter
from itertools import product
from check_boundary import greedy


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def difference(x,y):
    return tuple(a-b for a,b in zip(x,y))


def translate(A,u):
    y = tuple(dot(row,u) for row in A)
    return tuple(2*x for x in y)+(-dot(u,y),)


def matrix(mask,m,col):
    d = 2*m
    def entry(i,j):
        if i==j:
            return (d+1)*col
        i,j = sorted((i,j))
        return int(i<m<=j and mask>>(m*i+j-m)&1)
    return tuple(tuple(entry(i,j) for j in range(d)) for i in range(d))


def check(codes,m,q):
    d = 2*m
    a = len(codes)
    dirs = list(product(range(1,q+1),repeat=d))
    mats = [matrix(c,m,col) for col in (0,1) for c in codes]
    moves = {v:[translate(A,v) for A in mats] for v in dirs}
    collision = 0
    max_hit = 0
    for i in range(2*a):
        for j in range(i+1,2*a):
            hits = Counter(difference(moves[v][j],moves[v][i]) for v in dirs)
            rank = d
            if i//a==j//a:
                diff = codes[i%a]^codes[j%a]
                cols = [(diff>>(k*m)) & ((1<<m)-1) for k in range(m)]
                rank = 2*len(greedy(cols,(),range(m)))
            assert max(hits.values())<=q**(d-rank)
            max_hit = max(max_hit,max(hits.values()))
            collision += 1
    # Use an arbitrary nonsymmetric child. Work at base point zero.
    child = {(i,j) for i in range(a) for j in range(a) if (3*i+j)%4!=1}
    tests = 0
    for v in dirs:
        vec = v+(1,)
        for j in range(a):
            y = moves[v][a+j]
            # The identity row precedes this child.
            assert dot(vec,difference(y,moves[v][j]))>0
            for i in range(a):
                for u in dirs:
                    step = difference(moves[u][a+j],moves[u][i])
                    assert sum(step[:-1])>0
                    if (i,j) not in child:
                        continue
                    source = difference(y,step)
                    base = difference(source,moves[v][i])
                    delta = dot(vec,base)
                    z = difference(v,u)
                    D = [difference(c,b) for c,b in zip(mats[a+j],mats[i])]
                    assert delta==dot(z,tuple(dot(row,z) for row in D))
                    assert delta>=dot(z,z) and (delta==0)==(u==v)
                    if u==v:
                        assert not any(base)
                    tests += 1
        for i in range(d):
            # Compare two row bases shifted in one coordinate and in height.
            x = tuple(2*int(k==i) for k in range(d))+(0,)
            def score(y):
                return dot(vec,difference(y,moves[v][a-1]))
            answers = [score(x)>score((0,)*d+(2*s-1,)) for s in range(1,q+1)]
            assert sum(answers)==v[i]
    return tests,collision,max_hit


if __name__=='__main__':
    for codes,m,q in [([0,1],1,6),([0,9,14,7],2,3),(list(range(16)),2,2)]:
        print('support checks, label-type pairs, maximum multiplicity:',check(codes,m,q))
