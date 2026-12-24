"""Exact arithmetic on the sampled penalty distribution for binary matroids."""
from itertools import permutations, product
from math import comb, factorial
from random import Random

from check_boundary import greedy


def test(cols, rank, order, denominator, tight=False):
    n = len(cols)
    basis = set(range(rank))
    optimum = greedy(cols, (), order)
    d = len(optimum - basis)
    observed = [0] * (d+1)
    for bits in range(1 << n):
        inspected = [x for x in order if bits >> x & 1]
        kept = greedy(cols, basis.difference(inspected), inspected)
        error = len(kept - basis)
        assert error <= d
        observed[error] += (denominator-1)**(n-len(inspected))
    target = [comb(d, i)*(denominator**2-1)**(d-i)*denominator**(n-2*d)
              for i in range(d+1)]
    assert sum(observed) == sum(target) == denominator**n
    assert all(sum(observed[:i]) <= sum(target[:i]) for i in range(1, d+1))
    if tight:
        assert observed == target


if __name__ == '__main__':
    for pair in product(range(8), repeat=2):
        for order in permutations(range(5)):
            test([1, 2, 4, *pair], 3, order, 3)
    for order in permutations(range(6)):
        test([1, 2, 4]*2, 3, order, 5, tight=True)
    rng = Random(4132)
    for _ in range(300):
        n = rng.randint(5, 11)
        r = rng.randint(1, n-1)
        cols = [1 << i for i in range(r)] + [rng.randrange(1 << r) for _ in range(n-r)]
        test(cols, r, rng.sample(range(n), n), rng.randint(2, 11))
    print(64*factorial(5) + factorial(6) + 300, 'exact distribution checks passed')
