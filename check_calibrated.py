"""Exact integration over half-unit cells and residual order simplices."""
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial


def check(n, rank, slice_rank, price, symmetry):
    # Prices in half units. The child is drawn with a random relabelling.
    m = 2**n * factorial(n)
    ids = list(range(n))
    p = [[0]*n for _ in range(2)]
    q = [[[0]*n for _ in ids] for _ in range(2)]
    cost = [0,0]
    second = [0,0]
    energy = 0

    def moment(a,b):
        # scaled by (n+1)(n+2), indices 1..n are order statistics
        k,i=a
        l,j=b
        return (k*l*(n+1)+k*j+l*i)*(n+2)+min(i,j)*(max(i,j)+1)

    for bits in product(range(2),repeat=n):
        for perm in permutations(ids):
            thresholds = []
            for h,(r,y) in enumerate([(rank,[0]*n),(slice_rank,price)]):
                seq=sorted(ids,key=lambda i:(bits[i]-y[i],perm[i]))
                ts=[]
                for i in ids:
                    seen=set()
                    z=(2,0)
                    for j in seq:
                        if r(seen|{i})==r(seen):
                            z=(0,0)
                            break
                        if i==j:
                            continue
                        seen.add(j)
                        if r(seen|{i})==r(seen):
                            k=bits[j]-y[j]+y[i]
                            if k in (0,1):
                                q[h][i][j]+=1
                                z=(k,perm[j]+1)
                            elif k<0:
                                z=(0,0)
                            break
                    ts.append(z)
                    second[h]+=moment(z,z)
                    u=(bits[i],perm[i]+1)
                    if u<z:
                        p[h][i]+=1
                        cost[h]+=u[0]*(n+1)+u[1]
                thresholds.append(ts)
            for a,b in zip(*thresholds):
                energy+=moment(a,a)+moment(b,b)-2*moment(a,b)
    for h in range(2):
        assert second[h]==4*(n+2)*cost[h]
        assert all(q[h][i][j]==q[h][j][i] for i in ids for j in ids)
    for i in ids:
        assert len(symmetry)*p[0][i]==sum(p[1][s[i]] for s in symmetry)
    gap=F(cost[1]-cost[0],2*m*(n+1))
    movement=F(energy,4*m*(n+1)*(n+2))
    cubes=sum(abs(F(q[0][i][j]-q[1][i][j],m))**3 for i in ids for j in ids)
    assert cubes<=256*movement and movement<=4*gap
    print(m, 'cells, gap',gap,'threshold energy',movement,'edge cubes',cubes)


if __name__=='__main__':
    cyclic=[[(i+j)%4 for i in range(4)] for j in range(4)]
    U=lambda s:min(len(s),2)
    split=lambda s:int(0 in s)+int(bool(s-{0}))
    check(4,U,U,[0,1,1,0],cyclic)
    check(4,U,split,[0,1,0,0],cyclic)
    pairs=lambda s:len({i//2 for i in s})
    check(6,pairs,pairs,[1,0,0,1,0,1],[list(range(6)),[i^1 for i in range(6)]])
