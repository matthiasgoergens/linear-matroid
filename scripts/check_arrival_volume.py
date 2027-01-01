"""Exact averaging of all sample sizes and survivor sets on small examples."""
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import comb, log
from random import Random
from check_release_context import greedy, subsets, vamos


def test(rank, E, orders):
    @lru_cache(None)
    def volume(X):
        # Remove the last arrival. Its conditional win probability is r(X)/|X|.
        if not X:
            return Fraction()
        return (rank(X)+sum(volume(X-{x}) for x in X))/len(X)

    for X in subsets(E):
        b = sum(len(Y) == rank(X) == rank(Y) for Y in subsets(X))
        assert abs(float(volume(X))-log(b)) <= rank(X)+1e-10
    count = 0
    for order in orders:
        totals = [Fraction() for _ in range(len(E)+1)]
        for S in subsets(E):
            cheap = frozenset()
            keep = set()
            for x in order:
                if rank(cheap | {x}) > rank(cheap):
                    keep.add(x)
                if x in S:
                    cheap = cheap | {x}
            totals[len(S)] += volume(S)+volume(frozenset(keep))
        for k, value in enumerate(totals):
            assert value >= comb(len(E), k)*volume(E)
            count += 1
    return count


if __name__ == '__main__':
    count = 0
    E = frozenset(range(5))
    for mask in range(16):
        cols = [1, 2, mask & 3, mask >> 2, 3]
        table = {a: len(greedy(cols, (), a)) for a in subsets(E)}
        count += test(table.__getitem__, E, permutations(E))
    rng = Random(733)
    count += test(vamos, frozenset(range(8)), [rng.sample(range(8), 8) for _ in range(16)])
    print(count, 'order and sample-size inequalities checked')
