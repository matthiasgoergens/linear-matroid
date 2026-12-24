"""Exact block and Bernoulli averages for random ordered top-k families."""
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial
from random import Random


def check(n, family):
    targets = range(n)
    blocks = [(i, i+1) for i in range(0, n, 2)]
    exposed = dict.fromkeys(blocks, 0)
    for order in permutations(blocks):
        ahead = set()
        for pair in order:
            if any(set(pair) <= s and len(s & ahead) < k for s, k in family):
                exposed[pair] += 1
            ahead.update(pair)

    shadows = {}
    mass = dict.fromkeys(blocks, 0)
    for size in range(n+1):
        for subset in combinations(targets, size):
            t = frozenset(subset)
            edges = {pair for pair in combinations(subset, 2)
                     if any(set(pair) <= s and len(s & t) <= k+1
                            for s, k in family)}
            shadows[t] = edges
            for pair in blocks:
                if pair in edges:
                    mass[pair] += 3**(n-size)
    for pair in blocks:
        p = Fraction(exposed[pair], factorial(len(blocks)))
        q = Fraction(mass[pair], 4**n)
        assert p - Fraction(1, 2) <= 16*q, (family, pair, p, q)

    # Enumerating prefixes covers every T and every permutation with T first.
    # Each reported label precedes all other set members not yet reported.
    for order in permutations(targets):
        known = set()
        for s, k in family:
            report = [x for x in order if x in s][:k]
            left = set(s)
            for x in report:
                left.remove(x)
                known.update((x, y) for y in left)
        for size in range(2, n+1):
            for x, y in shadows[frozenset(order[:size])]:
                assert (x, y) in known or (y, x) in known, (family, order, size)
    return len(blocks)


if __name__ == '__main__':
    rng = Random(675621)
    checks = 0
    for trial in range(200):
        n = rng.choice((4, 6))
        family = []
        for _ in range(rng.randrange(12)):
            s = set(rng.sample(range(n), rng.randint(1, n)))
            k = 1 if trial % 2 else rng.randint(1, len(s))
            family.append((s, k))
        checks += check(n, family)
    print(f'{checks} exact pair bounds and all prefix decodings passed in 200 families')
