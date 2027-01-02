"""Exhaust small release masks and check the padding law with exact arithmetic."""
from fractions import Fraction as Q
from random import Random

from check_batch_repair import scan
from check_pair_tower import E, SUB, families


def rates():
    for t in (4, 8, 32):
        for prev in (1, 16, 1024):
            m = 16*t*prev
            p = Q(2, m)
            b = t*p
            for j in range(t, 2*t):
                a = j*p
                r = 1-(1-4*b)/((1-a)*(1-p))
                training = 1-(1-a)*(1-r)*(1-b)**2
                assert b <= r <= 4*b and training <= 6*b
                if prev == 1:
                    continue
                # Top up next-level training to the preceding padding law.
                d = Q(1, prev-1)
                extra = (d-training)/(1-training)
                assert 0 <= extra <= 1
                assert training+(1-training)*extra == d
                assert Q(1, prev)+(1-Q(1, prev))*d == Q(2, prev)


def check(bases, rng):
    table = {s: max(len(s & b) for b in bases) for s in SUB}
    order = rng.sample(sorted(E), len(E))
    basis = rng.choice(bases)
    rows = [s for s in SUB if s <= basis]
    f = {s: scan(table.__getitem__, basis-s, order) for s in rows}
    cases = gaps = 0
    for a in rows:
        def local(s):
            return set().union(*(f[a | {i}]-f[a] for i in s))

        # Vary the parent's larger training mask while enumerating
        # all colour and padding masks on the other rows.
        pool = f[a | rng.choice(rows)] - f[a]
        for pad in rows:
            if a & pad:
                continue
            shared = pool | local(pad)
            for colour in rows:
                if colour & a:
                    continue
                base = a | colour
                forced = f[a] | local(colour)
                miss = f[base | pad] - forced - shared
                for u in rows:
                    if not u <= pad:
                        continue
                    target = f[base | u]
                    assert forced <= target
                    pred = forced | scan(table.__getitem__, frozenset(forced | (basis-(base | u))),
                                         [x for x in order if x in shared-forced])
                    assert target - pred == target - forced - shared
                    assert len(target ^ pred) <= 2*len(miss)
                    assert target - f[base] <= shared | miss
                    cases += 1
                    gaps += bool(miss)
    return cases, gaps


if __name__ == '__main__':
    rates()
    rng = Random(712)
    cases = gaps = 0
    for count, bases in enumerate(families(), 1):
        c, g = check(bases, rng)
        cases += c
        gaps += g
    assert gaps > 0
    print(count, 'families,', cases, 'forecasts,', gaps, 'with nonempty padded gap')
