"""Enumerate the greedy laws for the two examples in JOINT_SPLITS.md."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def check(d, fair):
    m = 2*d - int(fair)
    groups = [range(m), range(m,2*m), range(2*m,6*d)]
    limits = [d,d,2*d]
    owner = {i: j for j, group in enumerate(groups) for i in group}
    h = F(1,d)
    law = [Counter(), Counter()]
    for bit in range(2):
        for exceptional, prob in enumerate((1-h,h)):
            counts = [d,d,d]
            if exceptional:
                counts[1-bit] = 0
                counts[2] = 2*d
            for group, k in zip(groups, counts):
                prob /= comb(len(group),k)
            choices = [combinations(group,k) for group,k in zip(groups,counts)]
            for parts in product(*choices):
                chosen = frozenset().union(*parts)
                order = sorted(owner, key=lambda i: (owner[i]!=bit, i not in chosen, i))
                assert set(order[:m]) == set(groups[bit])
                used = [0]*3
                basis = set()
                for i in order:
                    j = owner[i]
                    if used[j] < limits[j] and len(basis)<3*d:
                        basis.add(i)
                        used[j] += 1
                assert basis == chosen
                law[bit][chosen] += prob
        assert sum(law[bit].values()) == 1
    # Posterior bit is either fair or certain, so the mass of
    # single-support outcomes equals the mutual information in bits.
    info = slack = 0
    means = [[F(0)]*(6*d) for _ in range(2)]
    for basis in law[0].keys() | law[1].keys():
        a,b = (row[basis] for row in law)
        assert a == b or min(a,b) == 0
        if a != b:
            info += (a+b)/2
        for bit, mass in enumerate((a,b)):
            for i in basis:
                means[bit][i] += mass
        slack += (a+b)*(d-len(basis.intersection(groups[0])))/2
    assert info == h and slack == d*h/2
    if fair:
        assert all(a+b == 1 for a,b in zip(*means))
    movement = sum((a-b)**2/4 for a,b in zip(*means))
    assert movement == (F(1,2*m) if fair else d*h*h/4)
    print(d, fair, info, slack, movement)


if __name__ == '__main__':
    for size in (2,3):
        for variant in (False, True):
            check(size, variant)
