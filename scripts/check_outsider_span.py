"""Exhaust the simultaneous charged-outsider report on small matroids."""
from itertools import permutations
from check_rank_list import bits, subsets, small_matroids


def check(r, b, order):
    before = {}
    p = win = 0
    for x in order:
        before[x] = p
        if r[p | x] > r[p]:
            win |= x
        p |= x
    reports = comparisons = hidden = 0
    for g in subsets(b):
        c = b ^ g

        def price(a, t):
            return 2*(r[c | t] - r[c]) + (a & ~t).bit_count()

        def cap(a):
            return min(price(a, t) for t in subsets(a))

        for pivot in bits(g):
            rows = g & (before[pivot] | pivot)
            active = before[pivot] & ~b
            f = cap(active)
            for h in subsets(active):
                if cap(h) != f:
                    continue
                reports += 1
                hidden += bool(active ^ h)
                core = 0
                for t in subsets(h):
                    if price(h, t) == f:
                        core |= t
                assert price(h, core) == f
                assert r[c | core | (active ^ h)] == r[c | core]
                for s in subsets(rows):
                    forced = b ^ s

                    def cost(a, keep):
                        return 2*(r[forced | (a ^ keep)] - r[forced]) + keep.bit_count()

                    for allowed in subsets(active):
                        exact = min(cost(active, y) for y in subsets(allowed))
                        best = min(cost(h, y) for y in subsets(allowed & h & ~core))
                        assert exact == best
                        comparisons += 1
                    for y in subsets(h ^ core):
                        fix = forced | (h ^ y)
                        pool = s | y
                        assert r[fix | pool] == r[b]
                        for x in bits(pool):
                            pred = fix | (pool & before[x])
                            if r[pred | x] > r[pred]:
                                assert x & win
    return reports, comparisons, hidden


if __name__ == '__main__':
    totals = [0]*3
    for n in range(5):
        for rank in small_matroids(n):
            for basis in subsets((1 << n) - 1):
                if basis.bit_count() == rank[basis] == rank[-1]:
                    for order in permutations(bits((1 << n) - 1)):
                        counts = check(rank, basis, order)
                        totals = [a+b for a, b in zip(totals, counts)]
    print('reports, permitted-set tests, strict reports:', totals)
