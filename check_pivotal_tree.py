"""Exact checks for arbitrary interval trees using all possible interval splits."""
from fractions import Fraction as F
from functools import cache
from random import Random
from check_pivotal_graph import integral, vamos, greedy


@cache
def weights(n):
    return [integral([F(i == k) for i in range(n+1)]) for k in range(n+1)]


def check(rank, p, h):
    n = len(p)
    r = [rank({i for i in range(n) if s >> i & 1}) for s in range(1 << n)]
    breaks = sorted({a-x+b for a in (0,1) for x in p for b in (-2*h,-h,0,h)} | {-1,1})

    @cache
    def probe(l, u):
        # Contract the first l labels, retain [l,u).
        m = u-l
        base = (1 << l)-1
        ranktab = [r[base | s << l]-r[base] for s in range(1 << m)]
        q, w = ({(i,j): F(0) for i in range(n) for j in range(n)} for _ in range(2))
        value = [F(0)]*n
        budget = F(0)
        def mix(z):
            v = [F(1)]
            for x in z:
                v = [a*(1-x) for a in v]+[a*x for a in v]
            return v
        def rates(t):
            return [max(F(0),min(F(1),t+x)) for x in p[l:u]]
        for a,b in zip(breaks,breaks[1:]):
            if a < -1 or b > 1:
                continue
            for k,c in enumerate(weights(m+1)):
                t = a+(b-a)*k/(m+1)
                weight = c*(b-a)
                z, zz = rates(t), rates(t+h)
                for v in (mix(z), mix(zz)):
                    budget += weight*sum(x*y for x,y in zip(ranktab,v))
                for i in range(m):
                    x = i+l
                    ib = 1 << i
                    for shifted,table in ((False,q),(True,w)):
                        if a+p[x] < 0 or b+p[x] > 1-(h if shifted else 0):
                            continue
                        y = zz[:i]+z[i:] if shifted else z.copy()
                        y[i] = 0
                        v = mix(y)
                        span = [ranktab[s | ib] == ranktab[s] for s in range(1 << m)]
                        if shifted:
                            value[x] += h*weight*sum(d for s,d in enumerate(v) if not span[s])
                        for j in range(m):
                            if i == j:
                                continue
                            if a+p[l+j] < (h if shifted else 0) or b+p[l+j] > (1-2*h if shifted else 1):
                                continue
                            jb = 1 << j
                            table[x,l+j] += weight*sum(d for s,d in enumerate(v)
                                if span[s | jb] and not span[s & ~jb])
        for i in range(l,u):
            assert sum(w[i,j] for j in range(n)) <= 1
            for j in range(n):
                assert q[i,j] == q[j,i]
                assert q[i,j]-5*h <= w[i,j] <= q[i,j]+h
        return budget,value,w,q

    splits = births = 0
    for l in range(n):
        for u in range(l+2,n+1):
            budget,v,w,q = probe(l,u)
            for k in range(l+1,u):
                splits += 1
                change = 0
                for a,b in ((l,k),(k,u)):
                    cost,y,z,rq = probe(a,b)
                    change += cost
                    for i in range(a,b):
                        d = abs(y[i]-v[i])
                        change += d
                        for j in range(n):
                            assert h*h*abs(z[i,j]-w[i,j]) <= d
                            births += q[i,j] <= 8*h and rq[i,j] >= 16*h
                assert change <= budget
    return splits,births


if __name__ == '__main__':
    rng = Random(137)
    results = [check(vamos, [F(1,2)]*8, F(1,24))]
    for _ in range(5):
        cols = [rng.randrange(8) for _ in range(6)]
        results.append(check(lambda a: len(greedy(cols, (), a)),
                             [F(rng.randrange(5),4) for _ in cols], F(1,32)))
    print(sum(x for x,_ in results), 'interval splits,',
          sum(y for _,y in results), 'low-to-high transitions')
