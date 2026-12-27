"""Exact one-round check on every two-by-two graph. No numerical solver."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from check_pivot_descent import D, N, outcomes, possible, vertices

bits = list(product(range(2), repeat=N))


def cost(s):
    i, j, k, l = s
    return -i-j + max(k,l) + 5*i*(1-l)


def cuts(a):
    last = 0
    for t in sorted(set(a) | {D}):
        if t:
            yield t-last, tuple(int(v >= t) for v in a)
        last = t


def extension(a):
    return sum(w*cost(s) for w,s in cuts(a))


def dist(x, a):
    return sum((u-v)**2 for u,v in zip(x,a))


def face(x, perm):
    blocks = []
    s = [0]*N
    for i in perm:
        old = cost(s)
        s[i] = 1
        blocks.append(([i], Q(x[i]+old-cost(s))))
        while len(blocks) >= 2 and blocks[-2][1] < blocks[-1][1]:
            b,v = blocks.pop()
            a,u = blocks.pop()
            blocks.append((a+b, (u*len(a)+v*len(b))/len(a+b)))
    return tuple(max(0,min(D,v)) for i in vertices for b,v in blocks if i in b)


def scans(edges, a, width=D, paid=(0,)*N, prob=Q(1)):
    if not width:
        g = tuple((1 if i < 2 else -1) if paid[i] else 0 for i in vertices)
        y = tuple(max(0,min(D,t-u*w)) for t,u,w in zip(a,g,paid))
        assert all(y[i] <= y[j] for i,j in edges)
        assert extension(y) <= extension(a)+sum(paid)
        yield prob, tuple(t-4*u for t,u in zip(a,g)), min(cost(s) for _,s in cuts(y))
        return
    band = tuple((i,j) for i,j in edges if not paid[i] and not paid[j]
                 and 0 < a[i]-a[j] <= width and (width == 1 or width < 2*(a[i]-a[j])))
    for victims,count in outcomes(band).items():
        p = tuple(width if i in victims else paid[i] for i in vertices)
        yield from scans(edges,a,width//2,p,prob*count/24)


def check():
    cases = 0
    for x in product((-1,2,5),repeat=N):
        a = min((face(x,p) for p in permutations(vertices)),
                key=lambda z: 2*extension(z)+dist(x,z))
        for flags in bits:
            edges = [e for e,on in zip(possible,flags) if on]
            nu = 2 if any(len(set(e+f)) == 4 for e,f in combinations(edges,2)) else int(bool(edges))
            law = list(scans(edges,a))
            assert sum(p for p,_,_ in law) == 1
            for s in bits:
                if any(s[i] > s[j] for i,j in edges):
                    continue
                b = tuple(D*i for i in s)
                assert extension(a)-D*cost(s) <= sum((u-v)*(v-w) for u,v,w in zip(x,a,b))
                assert sum(p*(dist(z,b)+2*D*(c-cost(s))) for p,z,c in law) <= dist(x,b)+36*nu
                cases += 1
    print(cases, "state, graph, feasible benchmark triples passed")


if __name__ == "__main__":
    check()
