"""Test all cuts against all lifted releases. No comparison costs simulated."""
from itertools import permutations
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_exchange_boundary import subsets


def check(order, B, rank):
    E = frozenset(order)
    answers = {S: (B-S) | scan(rank, B-S, [x for x in order if x in S])
               for S in subsets(E)}
    for U in answers:
        counts = [len(A & U) for A in answers.values()]
        high = answers[B ^ U]
        low = answers[E - (B ^ U)]
        assert min(counts) == len(low & U)
        assert max(counts) == len(high & U)
        assert max(counts)-min(counts) == len(high-B)+len(low-B)


def test():
    for mask in range(64):
        columns = [1, 2, 4, mask & 7, mask >> 3]
        table = {a: len(greedy(columns, (), a)) for a in subsets(range(5))}
        for order in permutations(range(5)):
            check(order, frozenset(range(3)), table.__getitem__)
    rng = Random(20261227)
    for _ in range(100):
        B = frozenset(scan(vamos, set(), rng.sample(range(8), 8)))
        check(rng.sample(range(8), 8), B, vamos)
    print('7680 binary and 100 Vamos cases, all cuts and releases')


if __name__ == '__main__':
    test()
