"""Check the expiry code, comparison search and projected bases."""
from itertools import product, permutations
from random import Random
from check_seal import parts
from check_batch_repair import scan, vamos
from check_boundary import greedy


def dates(P, U, edges):
    live = set(range(len(U)))
    d = [-1] * len(U)
    forest = []
    while live:
        z = min(live, key=U.__getitem__)
        t = U[z]
        ready = {v for v in live if P[v] <= t}
        group, = [g for g in parts(ready, edges)[0] if z in g]
        forest.extend(parts(group, edges)[1])
        for v in group:
            d[v] = t
        live -= group
    assert all(P[v] <= t <= U[v] for v, t in enumerate(d))
    assert all(d[x] == d[y] or d[x] < P[y] for x,y in edges)
    code = tuple(sum(x == v for x,y in forest) for v in range(len(U))) + tuple(
        sum(y == v for x,y in forest) for v in range(len(U)))
    return tuple(d), code


def exhaust():
    total = 0
    for bits in product(range(2), repeat=6):
        es = [e for e, b in zip(permutations(range(3),2), bits) if b]
        for U in product(range(4), repeat=3):
            seen = {}
            for p in product(*(range(u+1) for u in U)):
                if all(p[x] <= p[y] for x,y in es):
                    d, code = dates(p, U, es)
                    assert seen.setdefault(code, d) == d
                    total += 1
    return total


def menu(rank, L, U):
    # Public enumeration. Relax realizability by the weights.
    V = set(range(len(U)))
    for mask in product(range(2), repeat=len(V)):
        B = {x for x in V if mask[x]}
        if len(B) != rank(V) or rank(B) != len(B):
            continue
        edges = [(x,y) for x in B for y in V-B if rank(B-{x}|{y}) == len(B)]
        for d in product(*(sorted({v for v in U if l<=v<=u}) for l,u in zip(L,U))):
            if any(d[x] > d[y] for x,y in edges):
                continue
            same = [(x,y) for x,y in edges if d[x] == d[y]]
            if any(min(U[x] for x in g) != d[next(iter(g))] for g in parts(V,same)[0]):
                continue
            cross = [(x,y) for x,y in edges if d[x] < d[y]]
            tests = [d[x]+1 if x in B else
                     max((d[i]+1 for i,j in cross if j == x),default=0) for x in range(len(V))]
            yield B, d, cross, tests


def trial(rank, order, rng, b):
    n = len(order)
    p = [0]*n
    for v,t in zip(order, sorted(rng.randrange(8) for _ in order)):
        p[v] = t
    L = [max(0,t-rng.randrange(6)) for t in p]
    U = [min(7,t+rng.randrange(6)) for t in p]
    opt = scan(rank,set(),order)
    records = list(menu(rank,L,U))
    mass = [1]*len(records)
    lo,hi = L.copy(),U.copy()
    for v in range(n):
        active = sorted((a[v],i) for i,(_,_,_,a) in enumerate(records) if lo[v]<a[v]<=hi[v])
        for _ in range(b):
            if not active:
                break
            tot = sum(mass[i] for _,i in active)
            seen = 0
            for q,i in active:
                seen += mass[i]
                if 2*seen >= tot:
                    break
            if p[v] >= q:
                lo[v] = q
            else:
                hi[v] = q-1
            active = [(t,i) for t,i in active if lo[v]<t<=hi[v]]
        for _,i in active:
            mass[i] *= 1+2**b
    assert sum(mass) <= len(records)*2**n

    def cover(es):
        pending = [(x,y) for x,y in es if hi[x] >= lo[y]]
        def go(E):
            if not E:
                return 0
            return 1 + min(go([e for e in E if v not in e]) for v in E[0])
        return go(pending)
    k,B,d = min(((cover(es),B,d) for B,d,es,_ in records), key=lambda r:r[0])
    assert 2**(b*k) <= len(records)*2**n
    pred = set()
    prior = set()
    for t in sorted(set(d)):
        block = [x for x in order if d[x] == t]
        local = scan(rank,B-set(block),block)
        assert local == scan(rank,prior,block)
        pred.update(local)
        prior.update(block)
    assert len(pred)==rank(pred)==rank(set(order)) and len(opt-pred)<=k
    return B != opt, k > 0, pred != opt


if __name__ == "__main__":
    print(exhaust(), "directed graph cases")
    rng = Random(771)
    cases = []
    for n in [6,7,8]:
        for _ in range(80):
            w = [rng.randrange(1,16) for _ in range(n)]
            rank = vamos if n==8 else lambda s: len(greedy(w,set(),s))
            b = rng.choice([0,1,1,2])
            cases.append((b,trial(rank,rng.sample(range(n),n),rng,b)))
    for b in range(3):
        group = [c for a,c in cases if a==b]
        print(b,len(group), "trials, different basis / positive cover / wrong prediction:", *map(sum,zip(*group)))
