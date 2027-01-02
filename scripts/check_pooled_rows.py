"""Exercise the pooled reduction. Explicit prefix scans stand in for probes."""
from random import Random
from check_batch_repair import scan, vamos
from check_circuit_birth import binary
from pooled_rows import predict


def check(rank, rows, seq, rng, k):
    cols = set(seq)-rows
    # Delay each column to just after its third most expensive later row.
    time = {b: (seq.index(b), 0, 0) for b in rows}
    for x in cols:
        dear = [b for b in reversed(seq) if b in rows and seq.index(b)>seq.index(x)
                and rank((rows-{b}) | {x}) == len(rows)]
        time[x] = ((seq.index(dear[2]), 1, x) if len(dear) >= 3
                   else (seq.index(x), 0, 0))
    old = sorted(seq, key=time.get)
    basis = scan(rank, set(), old)
    cells = {}
    earlier = {}
    for b in rows:
        g = max((a for a in basis if rank((basis-{a}) | {b}) == len(rows)), key=old.index)
        cells.setdefault(g, set()).add(b)
        earlier[b] = set(old[:old.index(g)])
    groups = list(cells.values())
    when, supports = {}, {}
    for i, x in enumerate(seq):
        start = sum(time[y] < (i, 0, 0) for y in old)
        for j in range(start, old.index(x)+1):
            p = set(old[:j])
            t = rows.copy()
            for b in rng.sample(sorted(rows), len(rows)):
                u = p | (t-{b})
                if rank(u | {x}) == rank(u):
                    t.remove(b)
            if len(t) <= k:
                when[x] = (j, i)
                if x in cols:
                    earlier[x] = p
                    supports[x] = t
                break
        assert x in when
    middle = sorted(seq, key=when.get)
    # A row must follow every move into its gap that really used its prefix.
    assert all(when[y] < when[x] for x in seq for y in earlier[x])
    ans, pivots, high = predict(rank, groups, supports, earlier,
                                lambda x,y: when[x] < when[y], rng)
    e = sum(max(0, sum(len(t & g) for t in supports.values())-2*len(g)) for g in groups)
    opt = scan(rank, set(), middle)
    assert ans <= opt and len(opt-ans) == len(high) <= e
    late = {x for i, x in enumerate(seq) if when[x][0] > sum(time[y] < (i,0,0) for y in old)}
    assert len(scan(rank,set(),seq) ^ ans) <= 2*len(late)+len(high)
    return bool(pivots), bool(high), bool(late), any(len(t)>2 for t in supports.values())


if __name__ == '__main__':
    rng = Random(307)
    # Stars from the incidence construction, with centre load up to 16.
    for degree in (3, 8, 16):
        n = 4*degree+1
        data = [1<<i for i in range(n)]
        for j in range(degree):
            for v, b in [(0, degree+1+2*j), (1+j, degree+2+2*j)]:
                data.append((1<<v) | (1<<b) | (1<<(3*degree+1+j)))
        seq = list(range(n,len(data)))+list(range(3*degree+1,n))+list(range(3*degree+1))
        assert check(binary(data),set(range(n)),seq,rng,3) == (True,False,False,True)
    rng = Random(307)
    counts = []
    for _ in range(3000):
        seq = rng.sample(range(8),8)
        rows = scan(vamos,set(),rng.sample(range(8),8))
        counts.append(check(vamos,rows,seq,rng,3))
        n = rng.randrange(3,10)
        r = binary([1<<i for i in range(n)] + [rng.randrange(1<<n) for _ in range(n)])
        counts.append(check(r,set(range(n)),rng.sample(range(2*n),2*n),rng,rng.randrange(2,6)))
    print('tested, peeled, projected, delayed, wide:', len(counts), *map(sum,zip(*counts)))
