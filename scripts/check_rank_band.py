"""Truncated and advanced cutoffs over every local list through four labels."""
from itertools import permutations
from check_rank_list import bits, small_matroids, subsets


def check(r, b, order):
    cuts = [0]
    for x in order:
        cuts.append(cuts[-1] | x)
    all_keys = cuts[-1]

    def greedy(c):
        return sum(x for p, x in zip(cuts, order) if r[c | p | x] > r[c | p])

    def verify_band(c, g, p, certificate, width, answer):
        assert not certificate & ~p
        remaining_rank = r[b] - r[c | certificate]
        assert remaining_rank <= width
        band = [x for x in order if x & g & ~p][:width]
        assert len(band)*remaining_rank <= width**2
        assert greedy(c | certificate) & sum(band) == answer & sum(band)

    w = greedy(0)
    cases = probes = advanced = improved = 0
    for g in subsets(b):
        if not g:
            continue
        c = b ^ g
        full = greedy(c)
        top = r[b]
        first = next((p for p, x in zip(cuts, order) if x & g & ~w), all_keys)
        slack = top - r[c | first]
        hidden = (g & w & ~full).bit_count()
        actual = (g & w).bit_count()
        for extra in subsets(all_keys ^ b):
            cases += 1
            d = g | extra
            u = all_keys & ~(d | c)
            k = (full & ~d).bit_count()
            rank = r[c | u] - r[c]
            assert k <= rank
            budget = top - r[c | (first & d)]
            assert budget <= slack + k
            for t in range(budget, g.bit_count()+1):
                probes += 1
                p = next(p for p in cuts if r[c | (p & d)] + t >= top)
                assert not (p & g & ~w)
                verify_band(c, g, p, p & d, t, full)
                assert 0 <= actual - (g & p).bit_count() <= t + hidden
            p = next(p for p in cuts if r[c | p | u] + slack >= top)
            gap = top - r[c | p]
            assert not (p & g & ~w)
            assert actual - (g & p).bit_count() <= gap + hidden
            assert gap <= slack + rank
            verify_band(c, g, p, p & full, gap, full)
            advanced += 1
            improved += gap < min(g.bit_count(), rank + slack)
    return cases, probes, advanced, improved


if __name__ == '__main__':
    counts = [0]*4
    for n in range(5):
        for rank in small_matroids(n):
            for basis in subsets((1 << n) - 1):
                if basis.bit_count() == rank[basis] == rank[-1]:
                    for order in permutations(bits((1 << n) - 1)):
                        counts = [a+b for a, b in zip(counts, check(rank, basis, order))]
    print('lists, truncated, advanced, improved:', counts)
