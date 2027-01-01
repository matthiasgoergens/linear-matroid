"""Exhaust the two quota corrections for three uniform rows and two hidden bits."""
from itertools import permutations, product

ALL = 63


def projected(ranks, q):
    hidden = range(4)
    raw = [min(sum(min(r, ((a >> (2*i)) & 3).bit_count() + z.bit_count())
                   for i, r in enumerate(ranks))
               - q[0]*(z & 1) - q[1]*(z >> 1) for z in hidden)
           for a in range(64)]
    return [x - raw[0] for x in raw]


def dual(r):
    return [a.bit_count() - r[ALL] + r[ALL ^ a] for a in range(64)]


def greedy(r, order):
    a = b = 0
    for bit in order:
        if r[a | bit] > r[a]:
            b |= bit
        a |= bit
    return b


def down(old, newrank, order):
    # Run greedy on the dual of the restriction to the old winners.
    kept = old
    for bit in reversed(order):
        if kept & bit and newrank[kept ^ bit] == newrank[kept]:
            kept ^= bit
    return kept


if __name__ == '__main__':
    total = both = 0
    for ranks in product(range(1, 4), repeat=3):
        for q in product(range(4), repeat=2):
            start = tuple(0 if x <= 1 else 3 for x in q)
            mid = tuple(max(x, y) for x, y in zip(q, start))
            r, s, t = (projected(ranks, b) for b in (start, mid, q))
            rev = dual(t)
            assert rev == projected(tuple(4-x for x in ranks), tuple(3-x for x in q))
            for order in permutations((1, 2, 4, 8, 16, 32)):
                a = greedy(r, order)
                b = down(a, s, order)
                c = ALL ^ down(ALL ^ b, rev, order[::-1])
                assert b == greedy(s, order) and c == greedy(t, order)
                assert (a ^ b).bit_count() + (b ^ c).bit_count() <= sum(
                    min(x, 3-x) for x in q)
                total += 1
                both += a != b and b != c
    print(total, 'orders checked;', both, 'changed on both steps')
