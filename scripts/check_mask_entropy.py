"""Exact checks for the block forecast, including partially revealed masks."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from random import Random

from check_batch_repair import scan, vamos
from check_circuit_birth import binary


def check(rank, n, rng):
    labels = list(range(n))
    masks = range(1 << n)
    full = (1 << n)-1
    sets = [{x for x in labels if s >> x & 1} for s in masks]
    r = [rank(s) for s in sets]
    rng.shuffle(labels)
    bases = []
    for s in sets:
        order = sorted(labels, key=lambda x: x in s)
        bases.append(sum(1 << x for x in scan(rank, set(), order)))

    @cache
    def u(d):
        return F(sum((b & d).bit_count() for b in bases), len(bases))

    groups = [0]*rng.randrange(3, n+1)
    for x in labels:
        groups[rng.randrange(len(groups))] |= 1 << x
    blocks = [d for d in groups if d]
    laws = {d: Counter(b & d for b in bases) for d in blocks}
    queried = [d for d in blocks if F(1,4) <= u(d) % 1 <= F(3,4)]
    rng.shuffle(queried)

    @cache
    def average(forced, random):
        if not random:
            return F(r[forced])
        d = random[0]
        return sum(count*average(forced | b, random[1:])
                   for b,count in laws[d].items())/len(bases)

    @cache
    def value(yes,no):
        rest = tuple(d for d in blocks if not d & (yes | no))
        return average(yes, rest)+u(no)

    deficit = r[full]-value(0,0)
    assert deficit >= 0
    errors = skips = 0
    for a in masks:
        yes = no = mistakes = 0
        for d in queried:
            y = value(yes | d,no)
            f = value(yes,no | d)
            prev = value(yes,no)
            assert min(y,f) >= prev and y+f-2*prev >= F(1,4)
            answer = bool(a & (d & -d))
            mistakes += answer != (y <= f)
            if answer:
                yes |= d
            else:
                no |= d
        upper = deficit + r[a]-u(a)+(yes & ~a).bit_count()+(no & a).bit_count()
        assert F(mistakes,8) <= value(yes,no)-value(0,0) <= upper
        errors += mistakes

        # SHARP_MASK: reveal the actual subset and charge only pure errors.
        yes = no = pure = 0
        for d in queried:
            y, f = value(yes | d,no), value(yes,no | d)
            prev = value(yes,no)
            assert min(y,f) >= prev and y+f-2*prev >= F(1,4)
            cost = (a & d) in (0,d) and bool(a & d) != (y <= f)
            pure += cost
            yes |= d & a
            no |= d & ~a
            assert value(yes,no)-prev >= F(cost,8)
        assert F(pure,8) <= value(yes,no)-value(0,0) <= deficit + r[a]-u(a)

        # MASK_SCALE: keep a skipped component random even at later steps.
        yes = no = pure = 0
        for d in queried:
            if a & d not in (0, d):
                skips += 1
                continue
            y, f = value(yes | d,no), value(yes,no | d)
            prev = value(yes,no)
            assert min(y,f) >= prev and y+f-2*prev >= F(1,4)
            pure += bool(a & d) != (y <= f)
            yes |= d & a
            no |= d & ~a
        assert F(pure,8) <= value(yes,no)-value(0,0) <= deficit + r[a]-u(a)

    # Test the separation bound on a mask law with correlated labels.
    support = [rng.choice(masks) for _ in range(25)]
    t = min((F(sum(bool(a & (1 << i)) != bool(a & (1 << j)) for a in support),
               len(support)) for i in labels for j in labels
             if not any(i in sets[d] and j in sets[d] for d in blocks)), default=1)
    assert deficit*t <= 2*sum(r[a]-u(a) for a in support)/len(support)
    return len(masks), errors, skips


if __name__ == '__main__':
    rng = Random(71)
    trials = []
    for _ in range(30):
        trials.append(check(binary([rng.randrange(16) for _ in range(8)]),8,rng))
        trials.append(check(vamos,8,rng))
    print(sum(n for n,_,_ in trials), 'mask checks,',sum(e for _,e,_ in trials),
          'forecast mistakes charged,', sum(s for _,_,s in trials), 'skips')
