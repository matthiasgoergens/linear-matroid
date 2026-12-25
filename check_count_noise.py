"""Exact small checks of the random-completion and count-forecast arguments."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from random import Random

from check_batch_repair import scan, vamos
from check_circuit_birth import binary


def check(rank, rng, p):
    E = set(range(8))
    rows = [set(rng.sample(range(8), 4)) for _ in range(9)]
    score = lambda x: sum(x in a for a in rows)
    B, C = [scan(rank, set(), rng.sample(range(8), 8)) for _ in range(2)]
    S = sum(rank(a)*2-len(a & B)-len(a & C) for a in rows)
    diff = sorted(B-C)
    rest = sorted(C-B, key=score, reverse=True)
    outcomes = []
    for bits in product((0, 1), repeat=len(diff)):
        X = {i for i,b in zip(diff,bits) if b}
        fixed = (B & C) | X
        H = fixed | scan(rank, fixed, rest)
        assert len(H) == len(B)
        assert sum(rank(a)-len(a & H) for a in rows) <= S
        outcomes.append((X, H, p**len(X)*(1-p)**(len(diff)-len(X))))

    # Arbitrary blocks stress (3) and the pointwise forecast before
    # applying the metric estimates. Use the last block as remainder.
    labels = rng.sample(range(8), 8)
    blocks = [set(labels[:3]), set(labels[3:6]), set(labels[6:])]
    mixed = 0
    laws = []
    for d in blocks:
        law = Counter()
        for X,H,prob in outcomes:
            law[frozenset(H & d)] += prob
        laws.append(law)
        mixed += bool(d & (B-C) and d & (C-B))
        # Direct coordinate derivative versus the binomial score.
        a = sum(prob*len(H & d)*(len(X & d)-p*len(d & (B-C)))
                for X,H,prob in outcomes)
        derivative = Q(0)
        for x in diff:
            by_set = {frozenset(X): len(H & d) for X,H,_ in outcomes}
            for X,H,prob in outcomes:
                if x in X:
                    continue
                inc = by_set[frozenset(X | {x})]-len(H & d)
                if x in d:
                    assert inc in (0,1)
                    derivative += prob*inc/(1-p)
                else:
                    assert inc in (-1,0)
        assert a == derivative*p*(1-p)

    @cache
    def value(yes, no):
        todo = [law.items() for d,law in zip(blocks,laws) if not d & (yes|no)]
        total = sum(prob*len(H & no) for _,H,prob in outcomes)
        for combination in product(*todo):
            weight = Q(1)
            selected = set(yes)
            for part, prob in combination:
                weight *= prob
                selected.update(part)
            total += weight*rank(selected)
        return total

    for mask in rows:
        yes = no = frozenset()
        for d,law in zip(blocks[:-1],laws):
            z = value(yes,no)
            y, n = value(yes|d,no), value(yes,no|d)
            mad = min(sum(prob*abs(len(s)-l) for s,prob in law.items())
                      for l in range(len(d)+1))
            assert min(y,n) >= z and y+n-2*z >= mad
            if min(d) in mask:
                yes |= d
            else:
                no |= d
        terminal = rank(mask)+sum(prob*len(H-mask) for _,H,prob in outcomes)
        assert value(yes,no) <= terminal+len(yes-mask)+len(no & mask)
    return mixed


if __name__ == '__main__':
    rng = Random(9478)
    mixed = sum(check(vamos if i%2 else binary([rng.randrange(16) for _ in range(8)]),
                      rng, Q(1+i%4, 5)) for i in range(500))
    print('500 completions,',mixed,'blocks meeting both basis differences')
