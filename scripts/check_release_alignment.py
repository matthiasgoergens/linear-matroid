"""Exact cut, release-window and projection averages on small matroids."""
from itertools import permutations
from math import comb
from check_rank_list import bits, small_matroids, subsets


def check(rank, basis, order):
    r = rank[-1]
    rows = list(subsets(basis))
    answers = {}
    covered = [0] * (r + 1)
    for c in rows:
        pool = c
        picked = 0
        for x in order:
            if rank[pool | x] > rank[pool]:
                picked |= x
            pool |= x
        answers[c] = picked
        covered[r - rank[c]] |= picked
    for h in range(1, r + 1):
        covered[h] |= covered[h - 1]
    winners = answers[0]
    prefix = k = 0
    for x in (0, *order):
        prefix |= x
        k = rank[prefix]
        gap = min(rank[prefix | e] - k for e in rows if rank[e] == k)
        total = 0
        counts = [0] * (r + 1)
        for c in rows:
            t = rank[c]
            got = (prefix & answers[c]).bit_count()
            assert got + t == rank[c | prefix]
            assert not answers[c] & ~winners
            total += got
            counts[t] += got
        # v = E got - k/2 for a fair random contraction
        four_v = 4 * total - 2 * k * len(rows)
        assert gap * len(rows) <= four_v <= 4 * gap * len(rows)
        if r > 1:
            for t, count in enumerate(counts):
                excess = r * count - k * (r - t) * comb(r, t)
                assert t * (r - t) * gap * comb(r, t) <= (r - 1) * excess
                assert excess <= r * gap * comb(r, t)
        block = 0
        for h, y in enumerate(bits_in_order(winners & ~prefix, order), 1):
            block |= y
            assert (covered[h] & block).bit_count() + gap >= h


def bits_in_order(mask, order):
    return (x for x in order if mask & x)


if __name__ == '__main__':
    count = 0
    for n in range(5):
        for rank in small_matroids(n):
            for basis in subsets((1 << n) - 1):
                if basis.bit_count() == rank[basis] == rank[-1]:
                    for order in permutations(bits((1 << n) - 1)):
                        check(rank, basis, order)
                        count += 1
    print(count, 'matroid, basis and order triples checked')
