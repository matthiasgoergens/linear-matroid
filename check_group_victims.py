"""Exact conditional-winner and actual certificate counts."""
from itertools import product, combinations
from fractions import Fraction as Q
from collections import Counter
from check_mask_boundary import greedy


def audit(bases, n, law, own, groups, factor):
    mass = sum(law.values())
    p = Q(sum(w for s, w in law.items() if s & 1), mass)
    assert all(sum(w for s, w in law.items() if s >> i & 1) == mass*p
               for i in range(n))
    q = [Q(sum(w for s, w in law.items() if bases[s] >> i & 1), mass*p)
         for i in range(n)]
    kept = victims = arcs = 0
    for s, w in law.items():
        f = bases[s]
        live = f
        for i in range(n):
            x = 1 << i
            if not s & x:
                live |= bases[s | own[i]] & x
        killed = 0
        for a in groups:
            hit = f & ~bases[s | a]
            assert hit.bit_count() <= (a & ~s).bit_count()
            killed |= hit
            arcs += w*hit.bit_count()
        assert not bases[-1] & (~live | killed)
        kept += w*live.bit_count()
        victims += w*killed.bit_count()
    assert kept <= mass*sum(q)
    if factor:
        assert arcs <= (1-p)*mass*sum(q)
    bill = factor*arcs if factor else arcs + sum(
        w*(bases[s] & sum(1 << i for i in range(n)
                         if not (bases[s | own[i]] >> i & 1))).bit_count()
        for s, w in law.items())
    assert (mass*p*sum(x*(1-x) for x in q))**2 <= victims*bill
    return victims > 0


def main():
    # Two strata with exactly one of two packets. The first two
    # packets have two labels each. Also check a single large stratum.
    packets = [3,12,16,32]
    own = [3,3,12,12,16,32]
    strat = Counter(a+b for a in packets[:2] for b in packets[2:])
    fixed = Counter(sum(c) for c in combinations(packets, 2))
    # Three independent ternary sources. Each label tests two of them.
    tests = [(0,1),(1,2),(2,0),(1,0),(2,1),(0,2)]
    overlap = Counter(sum(1 << i for i,(j,k) in enumerate(tests)
                          if (u[j]+2*u[k]) % 3 == 1)
                      for u in product(range(3), repeat=3))
    groups = [sum(1 << i for i,t in enumerate(tests) if j in t) for j in range(3)]
    regimes = [(strat,own,packets,1), (fixed,own,packets,1),
               (overlap,[63]*6,groups,None)]
    positive = [0]*len(regimes)
    for cols in product(range(4), repeat=6):
        bases = [greedy(cols, s) for s in range(64)]
        for j, regime in enumerate(regimes):
            positive[j] += audit(bases, 6, *regime)
    print('4096 binary matrices per law, cases with victims:', positive)


if __name__ == '__main__':
    main()
