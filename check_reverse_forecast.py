"""Check leave-one-out forecasts, message mass and the compiled sorter."""
from itertools import permutations
from fractions import Fraction
from functools import cache

from check_circuit_birth import binary


def check(n, rank):
    full = (1 << n)-1
    h = (n-1).bit_length()
    r = [rank({i for i in range(n) if a >> i & 1}) for a in range(full+1)]

    def bits(a):
        while a:
            yield a & -a
            a &= a-1

    @cache
    def prefixes(order, d):
        cap = 1 << (h-d)
        return tuple(sum(1 << x for x in order[:i+cap]) for i in range(0,n,cap))

    def loss(cuts, s):
        prev = 0
        answer = s.bit_count()+r[full]
        for p in cuts:
            answer -= 2*(r[prev | (p & s)]-r[prev])
            prev = p
        return answer

    @cache
    def average(cuts):
        return Fraction(sum(loss(cuts,s) for s in range(full+1)), full+1)

    def slot(order, x, t, s):
        # Same bucket as the first previously placed label which spans
        # x jointly with its predecessors and the unexposed sample.
        a = s & ~t
        if r[a | x] == r[a]:
            return 0
        for j, y in enumerate(order):
            bit = 1 << y
            if bit & (t ^ x):
                a |= bit
                if r[a | x] == r[a]:
                    return j
        return (1 << h)-1

    def audit(order):
        cuts = [prefixes(order, d) for d in range(h+1)]
        H = [average(c) for c in cuts]
        assert H == sorted(H)
        target = {1 << x: j for j,x in enumerate(order)}
        mass = [Fraction(1)]
        for t in range(1,full+1):
            m = t.bit_count()
            choices = list(bits(t))
            l = h-max([0]+[d for d in range(1,h+1) if 4*H[d] <= m])
            prob = 0
            total = [0]*(h+1)
            for s in range(full+1):
                flags = [0]*(h+1)
                for x in choices:
                    v = slot(order,x,t,s)
                    length = (v ^ target[x]).bit_length()
                    # Unary suffix length followed by uniform bits.
                    prob += mass[t ^ x] / (2**(1+2*length))
                    for d in range(h-length+1,h+1):
                        total[d] += 1
                        flags[d] += bool(s & x) == (v < target[x])
                for d in range(1,h+1):
                    assert flags[d] <= loss(cuts[d],s)
            for d in range(1,h+1):
                assert total[d] <= 2*(full+1)*H[d]
            mass.append(prob / ((full+1)*m))
            lower = min(mass[t ^ x] for x in choices) / (2**(2+2*l))
            assert mass[-1] >= lower
        assert mass[-1] >= Fraction(1, 2**int(2*n+8*sum(H[1:])))
        return mass[-1]

    weights = {order:audit(order) for order in permutations(range(n))}
    assert sum(weights.values()) <= 1

    def run(less):
        candidates = weights
        while len(candidates)>1:
            # Weighted median insertion in public label order.
            for i in range(1,n):
                slots = [tuple(x for x in o if x <= i).index(i) for o in candidates]
                if min(slots) != max(slots):
                    break
            hist = [0]*(i+1)
            for j,w in zip(slots,candidates.values()):
                hist[j] += w
            j = next(j for j in range(i+1) if 2*sum(hist[:j+1]) >= sum(hist))
            a = [x for x in next(iter(candidates)) if x < i]
            if j and less(i,a[j-1]):
                keep = lambda k: k < j
            elif j<i and less(a[j],i):
                keep = lambda k: k > j
            else:
                keep = lambda k: k == j
            candidates = {o:candidates[o] for o,k in zip(candidates,slots) if keep(k)}
        return next(iter(candidates))

    for order in weights:
        assert run(lambda x,y: order.index(x)<order.index(y)) == order
    print('verified',len(weights),'orders, all masks and reveal sets')


if __name__ == '__main__':
    check(5, lambda s: min(2,len(s)))
    check(5, binary([1,1,2,3,0]))
    check(5, binary([1,2,4,3,6]))
