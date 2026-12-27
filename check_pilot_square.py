"""Exact masses for PILOT_SQUARE.md. Use rank scans for the insertion tests."""
from itertools import product
from math import prod
from check_batch_repair import scan, vamos


def check(rank, order, rows, groups):
    n = len(order)
    e = frozenset(order)
    outside = e-rows
    masks = [frozenset(x for x,b in zip(order,bits) if b)
             for bits in product(range(2), repeat=n)]

    def answer(s):
        return scan(rank, rows-s, [x for x in order if x in s])

    def surprises(s):
        return (rows & s) ^ answer(s)

    bits = {s: surprises(s) for s in masks}
    potential = {s: {x for x in order if x in bits[s | {x}]} for s in masks}
    saved = {}
    for s in masks:
        assert potential[s] & s == bits[s]
        eject = set()
        for x in e-s:
            changed = bits[s] ^ bits[s | {x}]
            assert not changed or (x in changed and len(changed) <= 2)
            eject |= changed - {x}
        saved[s] = eject
    reports = []
    for states in product(range(3), repeat=n):
        s = frozenset(x for x,b in zip(order,states) if b)
        tickets = {x for x,b in zip(order,states) if b == 2}
        kept = bits[s] | tickets
        one, two = rows | kept, outside | kept
        g, j = bits[one], bits[two]
        live1 = (rows & potential[s]) | ((tickets-bits[s]) & outside)
        live2 = (outside & potential[s]) | ((tickets-bits[s]) & rows)
        assert g-(bits[s] & outside) <= live1
        assert j-(bits[s] & rows) <= live2
        forced1 = saved[s] & (s-answer(s))
        forced2 = saved[s] & answer(s)
        assert forced1 & one <= answer(one)
        assert not forced2 & answer(two)
        savings = len(forced1 & live1)+len(forced2 & live2)
        assert savings == len(saved[s] & kept)
        z = (g & outside) | (j & rows)
        errors = (j & outside) | (g & rows)
        v = (potential[one] & outside) | (potential[two] & rows)
        assert errors <= bits[e] <= v and len(z) <= len(errors)
        assert potential[s] <= v
        pay = len(s)+len(live1)+len(live2)
        reports.append((states,s,pay,len(v),len(z),savings))

    denom = 144**n
    def rates(p):
        def mass(states):
            return prod((144-r,r-16,16)[b] for r,b in zip(p,states))
        weights = [mass(row[0]) for row in reports]
        assert sum(weights) == denom
        d = [sum(w for w,(_,s,*_) in zip(weights,reports) if x in potential[s])
             for x in order]
        lhs = sum(w*(4*n-9*pay-4*v+36*z)
                  for w,(_,_,pay,v,z,_) in zip(weights,reports))
        assert 16*lhs == sum((48-r)*(denom-4*a) for r,a in zip(p,d))
        return d, sum(w*row[-1] for w,row in zip(weights,reports))

    base, extra = rates([48]*n)
    var = sum(a*(denom-a) for a in base)
    assert 5*var**2 <= 18*extra*sum(base)*denom**2
    down, _ = rates([45]*n)
    assert 15*sum(down) <= 16*sum(base)
    for group in groups:
        up, _ = rates([96 if x in group else 48 for x in order])
        assert sum(2*a-b for x,a,b in zip(order,up,base) if x in group) >= 0
    return len(reports)*(2+len(groups))


if __name__ == '__main__':
    masks = [frozenset(x for x in range(4) if i >> x & 1) for i in range(16)]
    total = 0
    for rank in (lambda x: min(2,len(x)), lambda x: len({min(1,i) for i in x if i != 3})):
        for rows in masks:
            total += check(rank,[3,0,1,2],rows,masks)
    total += check(vamos,[6,1,3,7,0,2,4,5],frozenset([0,2,3,4,6]),
                   [{1,2,3},{0,3,6,7},{1,4,7}])
    print(total, 'weighted cases passed')
