"""Test exact block certificates with a fresh reference per block and polarity.

Direct greedy scans replace joint list extraction and the tiny endpoint solves.
"""
from itertools import permutations
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_exchange_boundary import subsets


def check(order, rank, rng):
    ground = frozenset(order)
    r = rank(ground)

    def dual(s):
        return len(s) + rank(ground - s) - r

    truth = scan(rank, set(), order)

    def certify(u, fixed, oracle, seq):
        ref = scan(oracle, set(), rng.sample(order, len(order)))
        outside = ref - u
        contenders = (ground - u) - ref
        cross = scan(oracle, outside,
                     [x for x in seq if x in contenders or x in ref & u])
        shortlist = cross & contenders
        contracted = outside | fixed
        free = shortlist | (u - known)
        result = scan(oracle, contracted, [x for x in seq if x in free])
        assert result == scan(oracle, contracted, seq)
        certified = fixed | (result & u)
        assert len(certified) >= len(ref & u) - len(shortlist)
        return certified, len(shortlist), len(ref & u)

    known = set()
    blocks = list(subsets(ground))
    rng.shuffle(blocks)
    for u in blocks + [ground]:
        win, a, b = certify(u, u & known & truth, rank, order)
        lose, c, d = certify(u, (u & known) - truth, dual, order[::-1])
        assert win <= truth and not lose & truth
        known |= win | lose
        assert len(u - known) <= len(u) - b - d + a + c
    assert known == ground


if __name__ == '__main__':
    rng = Random(418021)
    for mask in range(64):
        columns = [1, 2, 4, mask & 7, mask >> 3]
        table = {a: len(greedy(columns, (), a)) for a in subsets(range(5))}
        for order in permutations(range(5)):
            check(order, lambda a: table[frozenset(a)], rng)
    for _ in range(100):
        check(rng.sample(range(8), 8), vamos, rng)
    print('7680 ordered binary and 100 Vamos cases passed')
