"""Check projected basis brackets and the exact laminar correction on small stars."""
from itertools import permutations, product
from check_quota_corners import ALL, greedy, projected


def split(ranks, quota, lower):
    def score(a, z):
        return sum(min(r, ((a >> (2*i+b)) & 1) + ((z >> b) & 1))
                   for i, r in enumerate(ranks) for b in range(2)) - sum(
                       q*((z >> b) & 1) for b, q in enumerate(quota))
    ranks = [max(0, r-2) if lower else min(2, r) for r in ranks]
    val = [min(score(a, z) for z in range(4)) for a in range(64)]
    return [x-val[0] for x in val]


def star(ranks, q):
    def score(a, z):
        return sum(min(r, ((a >> (2*i)) & 3).bit_count()+z)
                   for i, r in enumerate(ranks)) - q*z
    val = [min(score(a, 0), score(a, 1)) for a in range(64)]
    return [x-val[0] for x in val]


def check_stars():
    tested = 0
    for ranks in product(range(4), repeat=3):
        base = star(ranks, 0)
        for q in range(4):
            r = star(ranks, q)
            for a in range(64):
                if base[a] != base[ALL] or base[a] != a.bit_count():
                    continue
                groups = [a & (3 << (2*i)) for i, s in enumerate(ranks) if s <= 2]
                cap = max(0, q-ranks.count(3))
                for x in range(64):
                    if x & ~a:
                        continue
                    hits = sum(bool(g & x) for g in groups)
                    assert min(cap, hits) == x.bit_count()+r[a ^ x]-r[a]
                    tested += 1
    return tested


def check_brackets():
    tested = 0
    for ranks in product(range(1, 4), repeat=3):
        for q in product(range(4), repeat=2):
            lo, hi = (split(ranks, q, low) for low in (True, False))
            r = projected(ranks, q)
            assert hi[ALL]-lo[ALL] <= 2*sum(min(x, 4-x) for x in ranks)
            for order in permutations((1, 2, 4, 8, 16, 32)):
                l, a, u = (greedy(y, order) for y in (lo, r, hi))
                assert (l & a) == l and (a & u) == a
                tested += 1
    return tested


if __name__ == '__main__':
    print(check_stars(), 'dual subset ranks;', check_brackets(), 'basis brackets')
