"""Audit the sampled flat against exhaustive delay optimisation. Oracles scan."""
from itertools import combinations
from random import Random
from check_batch_repair import scan, vamos
from check_circuit_birth import binary
from cell_screen import screen, predict


def check(rank, rows, seq, rng, cost, q, example=0):
    cols = set(seq)-rows
    p = {x: (i,0,0) for i,x in enumerate(seq)}
    d = p.copy()
    for x in cols:
        dear = [a for a in reversed(seq) if a in rows and p[a] > p[x]
                and rank((rows-{a}) | {x}) == len(rows)]
        if len(dear) >= 3:
            d[x] = (p[dear[2]][0],1,x)
    basis = scan(rank,set(),sorted(seq,key=d.get))
    def correct(graph):
        return {(g,a,x) for g,a,x in graph if p[x]<d[a]}
    args = (rank,rows,cols,basis,lambda b: [min(s,key=d.get) for s in b],
            lambda b: [max(s,key=d.get) for s in b],
            lambda b: [min(s,key=p.get) for s in b],lambda x,a: p[x]<d[a],rng)
    groups,early,late,forced,flat = screen(*args,thin=(q,cost,correct))

    def direct(x,time):
        prefix = {a for a in basis if d[a]<time}
        t = rows.copy()
        for b in sorted(rows):
            s = prefix | (t-{b})
            if rank(s | {x}) == rank(s):
                t.remove(b)
        return t
    true = {x: direct(x,p[x]) for x in cols}
    old = {x: direct(x,d[x]) for x in cols}
    def feasible(z):
        return all(sum(len(g & (old[x] if x in z else true[x])) for x in cols)
                   <= 2*len(g) for g in groups)
    options = [set(t) for i in range(len(cols)+1) for t in combinations(cols,i)
               if feasible(set(t))]
    def marker(z,x):
        return d[x] if x in z else p[x]
    ans,z,high,bill = predict(rank,groups,early,late,forced,
        lambda z,a,b: marker(z,a)<marker(z,b),rng,feasible_cost=cost)
    assert not high and feasible(z) and flat <= z
    assert cost(z) == min(cost(t) for t in options if flat <= t)
    assert ans == scan(rank,set(),sorted(seq,key=lambda x: marker(z,x)))
    gold = scan(rank,set(),seq)
    assert gold-z <= ans and len(gold ^ ans) <= bill == 2*rank(z)
    if example:
        assert min(map(cost,options)) == 1
        assert rank(screen(*args)[-1]) >= example
    return bool(flat), bool(forced-flat)


if __name__ == '__main__':
    rng = Random(799)
    stats = []
    for i in range(200):
        n = rng.randrange(3,8)
        rk = binary([1<<j for j in range(n)]+[rng.randrange(1<<n) for _ in range(n+1)])
        for rank,rows,seq in [(rk,set(range(n)),rng.sample(range(2*n+1),2*n+1)),
                              (vamos,scan(vamos,set(),rng.sample(range(8),8)),rng.sample(range(8),8))]:
            stats.append(check(rank,rows,seq,rng,rank if i%2 else len,2+i%9))
    print('instances, nonempty flats, extra forced:',len(stats),*map(sum,zip(*stats)))
    for k in range(2,9):
        n = 3*k+2
        vec = [1<<j for j in range(n)]+[(1<<(k+2))-1]*3
        vec += [(1<<j) | (3<<(k+2+2*j)) for j in range(k)]
        rk = binary(vec)
        check(rk,set(range(n)),[*range(n,len(vec)),*range(n)],rng,rk,6,k)
    print('rank-one separation passed')
