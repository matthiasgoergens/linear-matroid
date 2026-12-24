"""Check sampled exchange thresholds and repeated quantile comparisons."""
from fractions import Fraction
from itertools import combinations
from math import ceil, log
from random import Random

from check_boundary import greedy


def test(cols, rng, probability, tau):
    n = len(cols)
    order = rng.sample(range(n), n)
    weight = {x: i for i, x in enumerate(order)}
    optimum = frozenset(greedy(cols, (), order))
    bases = {frozenset(b) for b in combinations(range(n), len(optimum))
             if len(greedy(cols, (), b)) == len(b)}
    sample = [x for x in order if rng.random() < probability]
    inspected = set(sample)

    # Indices in the sorted sample, with -1 for a missing threshold.
    table = {}
    for b in bases:
        row = [-1] * n
        for x in set(order) - b:
            for i, y in enumerate(sample):
                if y in b and (b - {y}) | {x} in bases:
                    row[x] = i
        table[b] = row
        hits = sum(i >= 0 and weight[x] < weight[sample[i]]
                   for x, i in enumerate(row))
        assert hits >= len(inspected & (b - optimum))

    live = [optimum] + rng.sample(sorted(bases, key=sorted), rng.randrange(len(bases)+1))
    length = len(live)
    comparisons = 0
    for _ in range(n):
        x = rng.randrange(n)
        before = len(live)
        violated = sum(table[b][x] >= 0 and weight[x] < weight[sample[table[b][x]]]
                       for b in live)
        live.sort(key=lambda b: table[b][x], reverse=True)
        while True:
            count = ceil(tau * len(live))
            i = table[live[count-1]][x]
            if i < 0:
                break
            comparisons += 1
            if weight[x] >= weight[sample[i]]:
                break
            del live[:count]
            assert optimum in live
        assert Fraction(violated, before) <= Fraction(before-len(live), before) + tau
    assert comparisons <= n + log(length) / float(tau)
    return len(bases)


if __name__ == '__main__':
    rng = Random(13476)
    checked = 0
    for trial in range(3000):
        n = rng.randint(2, 11)
        r = rng.randint(0, n)
        cols = [1 << i for i in range(r)] + [rng.randrange(1 << r) for _ in range(n-r)]
        p = rng.choice([0, 1, rng.random(), rng.random()])
        den = rng.randint(1, 25)
        checked += test(cols, rng, p, Fraction(rng.randint(1, den), den))
    print(f'{checked} basis checks and 3000 threshold runs passed')
