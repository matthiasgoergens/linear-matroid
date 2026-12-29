"""Exact raw-coin enumeration for adaptive promotions and ticket replay."""
from fractions import Fraction as F
from itertools import product
from math import lcm, prod

from check_batch_repair import scan


# Per-label states retain enough information to recompute an outcome if
# *another* label changes its pilot bit and this label's flag changes.
# Each tuple is (pilot, promoted if high, ticket if low, ticket if high, mass).
# With a shared ticket uniform, every pilot label ticketed at the high
# threshold t/b is also ticketed at the low threshold t/a.
def raw_coins(a, b, t):
    assert 0 < t < a < b < 1
    both = a*t/b
    entries = (
        (1, 0, 1, 1, both),
        (1, 0, 1, 0, t-both),
        (1, 0, 0, 0, a-t),
        (0, 1, 0, 1, (b-a)*t/b),
        (0, 1, 0, 0, (b-a)*(1-t/b)),
        (0, 0, 0, 0, 1-b),
    )
    scale = lcm(*(mass.denominator for *_, mass in entries))
    states = [(*state, int(scale*mass)) for *state, mass in entries]
    assert sum(c[-1] for c in states) == scale
    ticket = int(t*scale)
    assert all(sum(c[-1] for c in states if c[i]) == ticket for i in (2, 3))
    return states, scale, ticket


def check(rank, orders, rows, rates, threshold=(1, 2)):
    a, b, rate, alpha, beta = rates
    states, scale, ticket = raw_coins(a, b, rate)
    n = len(orders[0])
    ground = frozenset(range(n))
    outside = ground - rows
    masks = [frozenset(j for j in ground if b >> j & 1) for b in range(1 << n)]

    def run(order):
        win = {s: scan(rank, rows-s, [x for x in order if x in s]) for s in masks}
        bits = {s: (rows & s) ^ win[s] for s in masks}
        potential = {s: frozenset(j for j in ground if j in bits[s | {j}]) for s in masks}
        return bits, potential

    cases = [run(order) for order in orders]
    num, den = threshold
    high = {s: frozenset(j for j in ground
                         if den*sum(j in d[s] for _, d in cases) > num*len(cases))
            for s in masks}
    for s in masks:
        for j in ground-s:
            old, new = high[s], high[s | {j}]
            side = rows if j in rows else outside
            assert (j in old) == (j in new)
            assert new & side <= old and old-side <= new

    outcomes = {}
    for raw in product(range(len(states)), repeat=n):
        coins = [states[i] for i in raw]
        s = frozenset(j for j in ground if coins[j][0])
        g = high[s]
        f = s | frozenset(j for j in g if coins[j][1])
        t = frozenset(j for j in ground if coins[j][3 if j in g else 2])
        assert t <= f
        mass = prod(c[-1] for c in coins)
        outcomes[raw] = s, f, t, mass

    replays = changed = 0
    for bits, d in cases:
        sides = {}
        for f in masks:
            for t in masks:
                if not t <= f:
                    continue
                kept = bits[f] | t
                one, two = rows | kept, outside | kept
                h = (bits[one] & rows) | (bits[two] & outside)
                z = (bits[one] & outside) | (bits[two] & rows)
                v = (d[one] & outside) | (d[two] & rows)
                assert h <= bits[ground] <= v
                assert z == bits[f] | (t & v) and len(z) <= len(h)
                sides[f, t] = h, z

        total = paid_mass = diagonal = errors = replay_mass = ticket_mass = 0
        for raw, (s, f, t, mass) in outcomes.items():
            g = high[s]
            h, z = sides[f, t]
            paid = len(f) + len(d[f]) + len(t-bits[f])
            # Keep an actual ticket. Otherwise
            # resample only the label's raw state conditional on a ticket.
            survival = 0
            for j in ground:
                if j in t:
                    survival += ticket*(j in z)
                    continue
                index = 3 if j in g else 2
                weight = 0
                for i, c in enumerate(states):
                    if not c[index]:
                        continue
                    ss, ff, tt, _ = outcomes[raw[:j]+(i,)+raw[j+1:]]
                    assert j in tt and (j in high[ss]) == (j in g)
                    _, zz = sides[ff, tt]
                    assert j not in bits[ground] or j in zz
                    survival += c[-1]*(j in zz)
                    weight += c[-1]
                    replays += 1
                    changed += bool((tt ^ t)-{j})
                assert weight == ticket

            assert ticket*len(bits[ground]) <= survival
            assert len(bits[f] & g)-len(bits[f]-g) >= len(bits[s] & g)-len(bits[s]-g)
            total += mass
            replay_mass += mass*survival
            ticket_mass += mass*len(t & z)
            paid_mass += mass*paid
            diagonal += mass*len(z)
            errors += mass*len(g ^ d[s])
        assert total == scale**n
        assert replay_mass == scale*ticket_mass
        assert paid_mass + alpha*replay_mass/ticket - beta*diagonal <= (
            (a+rate)*n*total + (b-a)*errors)
    return len(outcomes)*len(cases), replays, changed


if __name__ == '__main__':
    prior = [(0, 1, 2, 3), (3, 0, 2, 1), (2, 1, 0, 3)]
    examples = [lambda x: min(2, len(x)),
                lambda x: len({min(1, i) for i in x if i != 3})]
    r = F(158449, 62500)
    for rates in ((F(2, 9), F(2, 3), F(1, 9), F(4, 9), F(4)),
                  (F(257, 1000), F(83, 125), F(10537, 83000),
                   F(37761, 83000), F(921, 257)),
                  (2/(3*r), F(2, 3), 1/(3*r), (r+1)/(3*r), r+1)):
        runs = [check(rank, prior, frozenset(i for i in range(4) if b >> i & 1), rates)
                for rank in examples for b in range(16)]
        total, replays, changed = map(sum, zip(*runs))
        print('pilot rate', rates[0], total, 'weighted cases,', replays,
              'conditional redraws,', changed, 'changed other tickets')
