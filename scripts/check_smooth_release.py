"""Exact three-case and smoothing checks. Greedy scans replace the batch solvers."""
from fractions import Fraction
from functools import cache
from itertools import product
from random import Random

from check_batch_repair import scan
from check_cross_release import subsets
from check_pair_tower import E, SUB, families


Q = 3
MASKS = range(1 << Q)
BITS = [1 << i for i in range(Q)]
ELL = 8
P = Fraction(1, 8*ELL)
B = ELL*P
U = 4*B


def mass(mask, rate, size=Q):
    k = mask.bit_count()
    return rate**k * (1-rate)**(size-k)


def grid_weights():
    # Average over a. D is the union of two independent rate-b draws.
    weights = {key: Fraction() for key in product(MASKS, repeat=3)}
    for j in range(ELL, 2*ELL):
        a = j*P
        r = 1-(1-U)/((1-a)*(1-P))
        assert B <= r <= 4*B
        laws = [[mass(m, x) for m in MASKS] for x in (a, P, r)]
        for key in weights:
            weights[key] += laws[0][key[0]]*laws[1][key[1]]*laws[2][key[2]]/ELL
    assert sum(weights.values()) == 1
    return weights, [mass(m, 1-(1-B)**2) for m in MASKS]


WEIGHTS, EXTRA = grid_weights()


@cache
def split(win):
    # Test a single label's monotone Boolean membership function.
    fails = [sum(EXTRA[d] for d in MASKS if not win[h | d]) for h in MASKS]
    totals = [Fraction() for _ in range(3)]
    for (a, t, r), prob in WEIGHTS.items():
        h, u = a | r, a | r | t
        if not win[a | t] or win[h] or any(i & t and win[a | i] for i in BITS):
            continue
        nominees = [i for i in BITS if win[h | i]]
        choices = [i for i in nominees if i & t]
        if not choices:
            # In the conditional union, every other miss shares two rows.
            for v in subsets(t | r):
                if win[a | v] and not any(win[(u & ~v) | (a | i)] for i in BITS if i & v):
                    assert (t & v).bit_count() >= 2
            case = 0
        elif win[u ^ choices[0]]:
            i = choices[0]
            assert win[h | (t ^ i)]
            assert all(not (d & i) for d in MASKS if not win[h | d])
            case = 1
        else:
            assert len(choices) == 1
            i = choices[0]
            assert i & t and not i & h and not win[u ^ i]
            case = 2
        totals[case] += prob*fails[h]
    assert totals[0] <= (P/B)**2
    assert totals[1] <= (P/B)**2
    return tuple(totals)


@cache
def telescope(win, u, i):
    # Given U=u and i in T the j-grid is still uniform.
    assert win[u] and not win[u ^ i]
    rest = u ^ i

    def cdf(rate):
        return sum(mass(v, rate, rest.bit_count()) for v in subsets(rest) if win[v | i])

    gaps = 0
    for j in range(ELL, 2*ELL):
        a = j*P
        low = cdf(a/U)
        high = cdf((a + (1-a)*P)/U)
        assert low <= high <= cdf((a+P)/U)
        gaps += high-low
    assert gaps <= cdf(2*B/U)-cdf(B/U) <= 1
    # Recompute the unnormalised mass from the joint pilot/test masks.
    direct = sum(prob for (a, t, r), prob in WEIGHTS.items()
                 if a | t | r == u and t & i and win[a | t] and not win[a | i])
    assert direct == mass(u, U)*(P/U)*gaps/ELL
    return gaps/ELL


def check(rank, basis, order):
    rows = list(basis)
    free = [scan(rank, basis-{rows[i] for i in range(Q) if m & (1 << i)}, order)
            for m in MASKS]
    for m in MASKS:
        assert len(free[m]) == m.bit_count()
        assert all(free[m] <= free[m | i] for i in BITS)
    events = {x: tuple(x in answer for answer in free) for x in free[-1]}
    bounds = [sum(values) for values in zip(*(split(f) for f in events.values()))]
    critical = 0
    for u in MASKS:
        for i in BITS:
            if i & u:
                x, = free[u] - free[u ^ i]
                critical += mass(u, U)*(P/U)*telescope(events[x], u, i)
    assert bounds[2] <= critical <= Q*P/ELL
    return bounds


if __name__ == '__main__':
    rng = Random(314)
    positive = [0]*3
    trials = 0
    for bases in families():
        oracle = {s: max(len(s & b) for b in bases) for s in SUB}.__getitem__
        result = check(oracle, rng.choice(bases), rng.sample(sorted(E), len(E)))
        positive = [k + (v > 0) for k, v in zip(positive, result)]
        trials += 1
    assert all(positive)
    print(trials, 'rank-three basis families, nonzero cases', positive,
          'exact grid and conditional pivot bounds passed')
