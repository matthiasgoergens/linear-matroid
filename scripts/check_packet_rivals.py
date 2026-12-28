"""Cross-check packet scores, coarsening and reconstruction on binary matroids."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial
from random import Random
from packet_rivals import clusters, exact_scores, observations


def ranks(columns):
    @cache
    def rank(s):
        pivots = {}
        for i in s:
            x = columns[i]
            while x and x.bit_length() in pivots:
                x ^= pivots[x.bit_length()]
            if x:
                pivots[x.bit_length()] = x
        return len(pivots)
    return rank


def energy(packets, rank):
    n = len(packets)
    all_items = frozenset().union(*packets)
    cuts = []
    for s in range(n+1):
        for parts in combinations(packets, s):
            a = frozenset().union(*parts)
            cut = rank(a)+rank(all_items-a)-rank(all_items)
            cuts.append((cut, Fraction(cut, (n+1)*comb(n, s))))
    return max(c for c, _ in cuts), sum(e for _, e in cuts)


def check(packets, rank):
    n = len(packets)
    w = exact_scores(packets, rank)
    total = Counter()
    for order in permutations(range(n)):
        total.update(dict(observations(packets, rank, order)))
    assert all(total[e] == (n+1)*factorial(n)*v for e, v in w.items())
    k, f = energy(packets, rank)
    assert k <= 3*f and f <= k and sum(w.values()) == 2*f
    for i, j in combinations(range(n), 2):
        new = [p for h, p in enumerate(packets) if h not in (i, j)]
        new.append(packets[i] | packets[j])
        assert energy(new, rank)[1] == f - w[i, j]


def perturbation(packets, rank):
    # A one-rank truncation removes exactly one winner on each full scan.
    full = rank(frozenset().union(*packets))
    if not full:
        return
    truncated = lambda s: min(full-1, rank(s))
    original = exact_scores(packets, rank)
    changed = exact_scores(packets, truncated)
    m = len(packets)
    assert sum(max(abs(original[i, j]-changed[i, j]) for j in range(m) if i != j)
               for i in range(m)) <= 2
    assert abs(energy(packets, rank)[0] - energy(packets, truncated)[0]) <= 1


if __name__ == '__main__':
    rng = Random(717)
    for _ in range(200):
        r = ranks([rng.randrange(32) for j in range(10)])
        m = rng.randrange(2, 7)
        parts = [set([i]) for i in range(m)]
        for i in range(m, 10):
            rng.choice(parts).add(i)
        check(list(map(frozenset, parts)), r)
        perturbation(list(map(frozenset, parts)), r)
    for _ in range(100):
        # Independent circuits and singletons, with no supplied partition.
        columns = []
        expected = set()
        while len(columns) < 8:
            start = len(columns)
            size = rng.randint(1, min(5, 8-start))
            expected.add(frozenset(range(start, start+size)))
            columns.extend(1 << i for i in range(start, start+size-1))
            columns.append(sum(columns[start:]))
        assert set(clusters(range(8), ranks(columns), 5)) == expected
    # A connected four-label matroid, including parallel and series pairs.
    assert clusters(range(4), ranks([1, 1, 2, 3]), 4) == [frozenset(range(4))]
    assert set(clusters(range(4), ranks([1, 1, 2, 2]), 2, failure=.01, rng=rng)) == {
        frozenset([0, 1]), frozenset([2, 3])}
    print('200 score, potential and perturbation checks, 100 direct sums, connected and sampled checks passed')
