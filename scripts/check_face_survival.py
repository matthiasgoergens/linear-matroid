"""Exact rational drift and optimal adaptive survival on finite face families."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from random import Random

from check_batch_repair import vamos
from check_boundary import greedy


def check(n, rank, rng):
    e = frozenset(range(n))
    r = rank(e)
    bases = frozenset(frozenset(b) for b in combinations(e, r) if rank(set(b)) == r)
    # On each draw, the player may choose either of two partitions of its order.
    def split(order):
        cuts = [frozenset(order[:i]) for i in range(1, n) if rng.randrange(2)]
        quotas = [(s, rank(set(s))) for s in cuts]
        return frozenset(b for b in bases if all(len(b & s) == q for s, q in quotas))

    draws = []
    for _ in range(4):
        order = rng.sample(range(n), n)
        draws.append((split(order), split(order)))

    def mean(values):
        return sum(values, Q(0)) / len(draws)

    @lru_cache(None)
    def defect(b, f):
        return min(len(b-c) for c in f)

    beta = min(mean(min(defect(b, f) for f in pair) for pair in draws)
               for b in bases) / n
    pot = [Q(0), Q(1)]
    for i in range(2, len(bases)+1):
        pot.append(pot[-1] + Q(1, i*n))

    states = {bases}
    for pair in draws:
        for f in pair:
            states |= {s & f for s in states}
    transitions = 0
    for s in states:
        if not s:
            continue
        for pair in draws:
            for f in pair:
                child = s & f
                x = Q(sum(defect(b, f) for b in s), len(s)*n)
                assert pot[len(child)] + x*x <= pot[len(s)]
                transitions += 1

    @lru_cache(None)
    def best(s, k):
        if not s or not k:
            return Q(bool(s))
        return mean(max(best(s & f, k-1) for f in pair) for pair in draws)

    for k in range(1, 9):
        assert best(bases, k) <= pot[len(bases)]*(1-beta*beta/2)**k
    return transitions, beta > 0


if __name__ == '__main__':
    rng = Random(913)
    results = []
    for i in range(50):
        n = 8 if i < 5 else rng.randrange(3, 8)
        cols = [rng.getrandbits(n//2+1) for _ in range(n)]
        results.append(check(n, vamos if i < 5 else lambda s: len(greedy(cols, (), s)), rng))
    print(len(results), 'instances,', sum(t for t, _ in results), 'transitions,',
          sum(h for _, h in results), 'positive rates')
