"""Adaptive sweep, causal erasure and quantile simulation on correlated stars."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import log2
import check_late_flood as stars

H,N = 6,3
stars.H, stars.N = H,N
B,Y,roots,edges = stars.setup()
header = list(zip(roots,range(1,H+1)))
delta = F(1,4)


def sweep(law, order):
    leaves = {}
    def step(t, active, prior, hist):
        total = sum(prior.values())
        if not active:
            for x in prior:
                leaves[x] = hist
            return
        assert t<=H+1
        for y in order:
            if y not in active:
                continue
            parts = [dict(),dict(),dict()]
            for x,w in prior.items():
                parts[(x[y]<t)+(x[y]<t-1)][x] = w
            if F(total-sum(parts[0].values()),total) < delta:
                continue
            for reply,part in enumerate(parts):
                if part:
                    event = (y,t,reply,F(sum(part.values()),total))
                    step(t,active if reply==0 else active-{y},part,hist+[event])
            return
        step(t+1,active,prior,hist)
    step(1,set(order),law,[])
    return leaves


def decode(x,hist):
    order = sorted(B)
    for i,t in enumerate(roots):
        order.extend(y for y,v in zip(Y,x) if v==i)
        order.append(t)
    groups, actual = stars.close(B,edges,order,H+1)
    assert actual==roots
    reported = {i:t for i,t,r,_ in hist if r}
    lost = {i for i in range(N) if reported[i]>x[i]+1}
    # A missed outsider uses the unseen count on every encounter. The
    # others only use reports received by that trigger, tested below.
    tokens = {Y[i]:H-x[i] for i in lost}
    slots = {t:(j,j) for j,t in enumerate(roots)}
    slots.update({y:(0,H) if i in lost else (reported[i]-1,)*2 for i,y in enumerate(Y)})
    assert stars.walk(B,set(Y+roots),edges,header,slots,{},tokens,reverse=True)[0]==groups
    for i in range(N):
        if i not in lost:
            for t in range(1,H+1):
                assert (reported[i]<=t) == (x[i]<t)
    jump = 0
    cost = 0
    for i in lost:
        t0 = x[i]+1
        y,t,r,p = next(e for e in hist if e[0]==i and e[1]>t0)
        assert r==2
        cost -= log2(p)
        jump += p*p>=delta
    return len(lost),jump,cost


def requests(hist):
    for i,t,r,_ in hist:
        yield i,t-1,r==2
        if r!=2:
            yield i,t,r==1


def simulate(x,law,leaves,last):
    # The simulator sees extra comparisons but runs the original client.
    lo, hi = [0]*N, [H]*N
    prior = law
    paid = 0
    def probe(i,t):
        nonlocal paid,prior
        if lo[i]<t<=hi[i]:
            paid+=1
            ans = x[i]<t
            prior = {z:w for z,w in prior.items() if (z[i]<t)==ans}
            if ans:
                hi[i]=t-1
            else:
                lo[i]=t
        return hi[i]<t
    for i,t,ans in requests(leaves[x]):
        if lo[i]<t<=hi[i]:
            total = sum(prior.values())
            q = next(q for q in range(H+1)
                     if 4*sum(w for z,w in prior.items() if last[z][i]<=q)>=3*total)
            probe(i,q)
        assert probe(i,t)==ans
    return paid


def test(law,order):
    leaves = sweep(law,order)
    last = {x:[max([0]+[t for y,t,a in requests(h) if i==y and not a])
               for i in range(N)] for x,h in leaves.items()}
    total = sum(law.values())
    counts = defaultdict(int)
    miss = jump = surprise = paid = 0
    for x,hist in leaves.items():
        p = F(law[x],total)
        m,j,s = decode(x,hist)
        miss += p*m
        jump += p*j
        surprise += float(p)*s
        paid += p*simulate(x,law,leaves,last)
        counts[tuple(hist)] += p
    entropy = -sum(float(p)*log2(p) for p in counts.values())
    assert float(paid) <= 8*(N+entropy)
    assert entropy <= (log2(1/delta)+3)*N
    assert surprise <= N+float(miss)*log2(H)+1e-9
    return [round(float(v),4) for v in [miss,jump,paid,entropy]]


if __name__ == '__main__':
    all_slots = list(product(range(H),repeat=N))
    laws = {'product':{x:1 for x in all_slots},
            'dependent':{x:1+12*(x[0]==x[2])+9*(x[1]==x[2]) for x in all_slots},
            'burst':{(1,0,0):3,(1,4,4):1,(4,4,4):12}}
    for name,law in laws.items():
        for order in (list(range(N)),list(reversed(range(N)))):
            print(name,order,'misses, jumps, probes, bits:',test(law,order))
