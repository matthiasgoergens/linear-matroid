"""Exact release scores, zero-hit tails and packet prefix predictions."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from random import Random
from math import comb

from check_boundary import greedy


@lru_cache(None)
def exp_lower(a):
    """Rational lower bound on exp(-a) by odd Taylor truncation."""
    if a > 1:
        return exp_lower(a/2)**2
    value = Fraction(1)
    for i in range(9, 0, -1):
        value = 1 - a*value/i
    return value


def check(q, columns, order, rng):
    masks = range(1 << q)
    answers = [greedy(columns, [i for i in range(q) if not s & (1 << i)], order)
               for s in masks]
    winners = answers[-1]
    assert all(A <= winners and len(A) == s.bit_count() for s, A in enumerate(answers))
    d = {x: min(s.bit_count() for s in masks if x in answers[s]) for x in winners}

    # Randomly partition the winners, then add only losers later than the
    # final winner in their packet. Keep leftovers in a loser-only packet.
    rows = [[] for _ in range(rng.randint(1, q))]
    for x in order:
        if x in winners:
            rng.choice(rows).append(x)
    rows.append([])
    for x in order:
        if x not in winners:
            rng.choice([r for r in rows if not r or order.index(r[-1]) < order.index(x)]).append(x)
    rows = [r for r in rows if r]
    assert sorted(sum(rows, [])) == sorted(order)

    suffixes = []
    for row in rows:
        r = len(winners.intersection(row))
        assert set(row[:r]) == winners.intersection(row)
        suffixes.extend(frozenset(row[i:r]) for i in range(r))
    misses = []
    for A in answers:
        predicted = set()
        for row in rows:
            stop = max((i+1 for i, x in enumerate(row) if x in A), default=0)
            predicted.update(row[:stop])
        assert A <= predicted <= winners
        misses.append(len(winners - predicted))
        assert misses[-1] == sum(A.isdisjoint(X) for X in suffixes)

    stats = Counter(instances=1, samples=len(answers), high_depth=max(d.values()) > 1,
                    prefix_gains=sum(m < q-s.bit_count() for s, m in enumerate(misses)))
    for den in (2, 3):
        p = Fraction(1, den)
        # All probabilities have common denominator den**q.
        mass = [(den-1)**(q-s.bit_count()) for s in masks]
        assert sum(mass) == den**q
        tail = {}
        for bits in masks:
            X = frozenset(x for i, x in enumerate(winners) if bits & (1 << i))
            hist = [0]*(len(X)+1)
            for A, weight in zip(answers, mass):
                hist[len(A & X)] += weight
            # The score inequality including all nonzero tolerances.
            mean_hits = sum(y*v for y, v in enumerate(hist))
            for k in range(len(X)+1):
                prob = sum(hist[:k+1])
                moment = sum(s.bit_count()*v for s, v in zip(masks, mass)
                             if len(answers[s] & X) <= k)
                assert (q*p*prob-moment)*den**q >= (mean_hits-k*den**q)*prob
                stats['scores'] += 1
            # Integrate E_u Y / u exactly in the power basis, dropping
            # 1/(1-u) to keep the exponential argument rational.
            a = Fraction(0)
            for s in range(1, 1 << q):
                j = s.bit_count()
                a += len(answers[s] & X)*sum((-1)**i*comb(q-j, i)*p**(j+i)/(j+i)
                                            for i in range(q-j+1))
            assert a >= sum(p**d[x]/d[x] for x in X)
            tail[X] = exp_lower(a)
            assert hist[0] <= den**q * tail[X]
            stats['tails'] += 1
        actual = sum(m*w for m, w in zip(misses, mass))
        assert actual <= den**q * sum(tail[X] for X in suffixes)
        stats['packet bounds'] += 1
    return stats


def noisy(rng):
    # Probe a single packet with errors and an arbitrary subset of winners.
    stats = Counter()
    for _ in range(2000):
        n = rng.randrange(16, 1000)
        t = rng.randrange(n+1)
        winners = set(range(t)) ^ set(rng.sample(range(n), rng.randrange(7)))
        u = len(winners ^ set(range(t)))
        beta = Fraction(1, rng.randrange(1, 5))
        rate = rng.choice([0.01, 0.1, 0.5])
        hits = {x for x in winners if rng.random() < rate}
        l, r = 0, n
        while r-l >= 16:
            s = r-l
            h = s//4
            middle = range(l+h, r-h)
            low = len(hits.intersection(middle)) >= beta*s/8
            if l <= t <= r and beta*s > 32*u:
                if low:
                    assert t >= l+h
                elif t > r-h:
                    window = set(range(t-2*h, t-h))
                    assert window.issubset(middle)
                    assert len(window & hits) < beta*s/8
                    assert beta*len(window & winners) >= 5*beta*s/32
                    stats['window charges'] += 1
            if low:
                l += h
            else:
                r -= h
            stats['noisy steps'] += 1
    assert stats['window charges']
    return stats


if __name__ == '__main__':
    rng = Random(50761)
    total = Counter()
    # All two-column extensions of a binary rank-two basis, in every order.
    for extras in product(range(4), repeat=2):
        for order in permutations(range(4)):
            total.update(check(2, (1, 2) + extras, order, rng))
    for _ in range(120):
        q = rng.randint(3, 7)
        columns = [1 << i for i in range(q)]
        columns.extend(rng.getrandbits(q) for _ in range(rng.randint(1, 2*q)))
        order = rng.sample(range(len(columns)), len(columns))
        total.update(check(q, columns, order, rng))
    assert total['high_depth'] and total['prefix_gains']
    total.update(noisy(rng))
    print(dict(total))
