"""Exhaust small signed probes and audit a private-mask posterior tree."""
from itertools import product
from random import Random


def deadlines(requests, slots, b):
    n = len(slots)
    budget = n*b
    weights = [(2*budget+1)*2**n]*len(requests)
    start = sum(weights)
    unit = len(requests)*2**n
    misses = [0]*len(requests)
    wrong = misses.copy()
    cost = 0
    for row,x in enumerate(slots):
        active = {i:r[row] for i,r in enumerate(requests) if r[row]}
        low, high = 0, 100
        for _ in range(b):
            while True:
                mass = 0
                for j in sorted(active,key=active.get,reverse=True):
                    mass += weights[j]
                    if mass >= 2*unit:
                        p = active[j]
                        break
                else:
                    p = 0
                cost += bool(p)
                if p <= x:
                    low = max(p,low)
                    active = {i:y for i,y in active.items() if y>p}
                    assert sum(weights[i] for i in active) < 2*unit
                    for i in active:
                        weights[i] *= 2
                    break
                high = min(p,high)
                rejected = [i for i in active if active[i]>=p]
                assert sum(weights[i] for i in rejected) >= 2*unit
                for i in rejected:
                    del active[i]
                    weights[i] //= 2
                    wrong[i] += 1
        for i,r in enumerate(requests):
            misses[i] += low < r[row] < high
            assert wrong[i] <= sum(a>y for a,y in zip(r,slots))
    assert cost <= 5*budget+1 and sum(weights)<2*start
    h = (len(requests)-1).bit_length()
    assert all(m<=0 or b*m<=h+f for m,f in zip(misses,wrong))


def masked(rng):
    k, m, h = 3, 3, 10
    width = 13
    rows = range(width)
    records = [[rng.randrange(1,4097) for i in rows] for _ in range(2**h)]
    worlds = [(rng.randrange(len(records)), set(rng.sample(range(5),m)),
               [rng.randrange(4097) for i in rows]) for _ in range(70)]
    def visit(ids, weights, gaps, v, hits):
        def live(i,w):
            j = records[worlds[w][0]][i]
            return i in worlds[w][1] and gaps[i][0]<j<=gaps[i][1]
        i = max(rows,key=lambda i: sum(live(i,w) for w in ids))
        if k*sum(live(i,w) for w in ids)<=len(ids):
            for w in ids:
                assert 16*k*hits[w] <= 16*k*m+4*k*h+v
            return len(ids)*v
        paid = {w:hits[w]+live(i,w) for w in ids}
        def split(group,l,r,depth):
            if not group:
                return 0
            options = sorted((row[i],weights[z]) for z,row in enumerate(records) if l<row[i]<=r)
            if depth and options:
                rest = sum(w for _,w in options)
                for p,w in options:
                    rest -= 2*w
                    if rest <= 0:
                        break
                yes = {w for w in group if worlds[w][2][i]>=p}
                return split(yes,p,r,depth-1)+split(group-yes,l,p-1,depth-1)
            assert 120*k*sum(w for _,w in options)<=sum(weights)
            updated = [w*(16 if l<row[i]<=r else 1) for row,w in zip(records,weights)]
            return visit(group,updated,{**gaps,i:(l,r)},v+1,paid)
        return split(ids,*gaps[i],(120*k-1).bit_length())
    total = visit(set(range(len(worlds))),[1]*len(records),dict.fromkeys(rows,(0,4096)),0,
                  [0]*len(worlds))
    assert 15*total <= len(worlds)*(16*k*m+4*k*h)
    return total


if __name__ == '__main__':
    rng = Random(1938)
    for _ in range(16):
        requests = [[rng.randrange(9) for _ in range(3)] for i in range(16)]
        for slots in product(range(9),repeat=3):
            deadlines(requests,slots,rng.randrange(1,5))
    print('11664 signed cases passed')
    print('masked visits on 8 x 70 worlds:',sum(masked(rng) for _ in range(8)))
