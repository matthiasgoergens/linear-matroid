"""Audit local supports, projection shortfall and error on explicit scans."""
from random import Random
from check_batch_repair import scan, vamos
from check_circuit_birth import binary
from cell_screen import screen, predict


def check(rank, rows, seq, rng):
    cols = set(seq)-rows
    p = {x: (i,0,0) for i,x in enumerate(seq)}
    d = p.copy()
    for x in cols:
        dear = [a for a in reversed(seq) if a in rows and p[a] > p[x]
                and rank((rows-{a}) | {x}) == len(rows)]
        if len(dear) >= 3:
            d[x] = (p[dear[2]][0],1,x)
    old = sorted(seq,key=d.get)
    basis = scan(rank,set(),old)
    groups, early, late, required, tail = screen(rank, rows, cols, basis,
        lambda q: [min(s,key=d.get) for s in q], lambda q: [max(s,key=d.get) for s in q],
        lambda q: [min(s,key=p.get) for s in q], lambda x,a: p[x]<d[a], rng)
    true = {}
    for x in cols:
        for time, proposal in [(d[x],late[x]),(p[x],early[x])]:
            prefix = {a for a in basis if d[a]<time}
            t = rows.copy()
            for b in sorted(rows):
                s = prefix | (t-{b})
                if rank(s | {x}) == rank(s):
                    t.remove(b)
            true[x] = t
            if time == p[x] and x in required:
                continue
            assert rank(prefix | proposal | {x}) == rank(prefix | proposal)
            assert len(t)==len(proposal)
    excess = sum(max(0,sum(len(t & g) for t in true.values())-2*len(g)) for g in groups)
    def marker(z,x):
        return d[x] if x in z else p[x]
    ans,z,h,bill = predict(rank,groups,early,late,required,
                          lambda z,a,b: marker(z,a)<marker(z,b),rng)
    gold = scan(rank,set(),seq)
    mid = scan(rank,set(),sorted(seq,key=lambda x: marker(z,x)))
    assert ans <= mid and len(mid-ans)==len(h)
    assert len(gold ^ ans) <= bill <= 2*excess
    return bool(tail),bool(required-tail),bool(h),bool(z),max(map(len,true.values()),default=0)


if __name__ == '__main__':
    rng = Random(347)
    stats = []
    for _ in range(400):
        stats.append(check(vamos,scan(vamos,set(),rng.sample(range(8),8)),rng.sample(range(8),8),rng))
        n = rng.randrange(3,9)
        rk = binary([1<<i for i in range(n)]+[rng.randrange(1<<n) for _ in range(n+2)])
        stats.append(check(rk,set(range(n)),rng.sample(range(2*n+2),2*n+2),rng))
    print('tested, tail, wide local, projected, delayed:',len(stats),
          *[sum(s[i] for s in stats) for i in range(4)])
    for n in (8,32,128):
        rk = binary([1<<i for i in range(n)]+[(1<<n)-1])
        assert check(rk,set(range(n)),[n,*range(n)],rng)==(False,False,False,False,n)
    print('wide columns passed')
    n = 7
    rk = binary([1<<i for i in range(n)]+[(1<<n)-1]+[1 | (1<<i) for i in range(1,n)])
    assert check(rk,set(range(n)),[*range(n,2*n),*range(n)],rng)[1]
    print('oversized local support passed')
