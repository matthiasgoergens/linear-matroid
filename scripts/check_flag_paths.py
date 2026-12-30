"""Check path fitting against all orders and nested pairs on small grids."""
from itertools import combinations, permutations, product
from random import Random

from check_flag_radius import ranks, greedy


def check(columns, buckets, z):
    n = len(columns)
    blue = len(buckets)//2
    rank = ranks(columns, 4)
    bits = [1 << x for x in range(n)]
    red = sum(bits[x] for b in buckets[blue:] for x in b)
    masks = [sum(bits[x] for x in b) for b in buckets]
    target = [sum(bits[x] for x in range(n) if z[x] >= j) for j in (1, 2)]
    paths = {}
    for places in combinations(range(len(buckets)), blue):
        i, j = iter(range(blue)), iter(range(blue, len(buckets)))
        path = [next(i if pos in places else j) for pos in range(len(buckets))]
        paths[places] = path

    def cost(path, y):
        pre = 0
        total = 0
        for b in path:
            a = masks[b]
            s = a & ~y
            post = pre | a
            # Blue uses primal ranks over pre. Red uses dual ranks over the suffix.
            def r(u):
                if b < blue:
                    return rank[pre | u] - rank[pre]
                return u.bit_count() + rank[post ^ u] - rank[post]
            total += (a & y).bit_count() - r(a) + 2*r(s)
            pre = post
        return total

    costs = [{p: cost(t, y) for p, t in paths.items()} for y in target]
    opt = sum(min(c.values()) for c in costs)
    pairs = [(p, q) for p in paths for q in paths if all(i <= j for i, j in zip(p, q))]
    assert min(costs[0][p]+costs[1][q] for p, q in pairs) == opt
    worst = -1
    for order in product(*(permutations(b) for b in buckets)):
        answers = {p: greedy(rank, [bits[x] for b in t for x in order[b]]) ^ red
                   for p, t in paths.items()}
        errors = [{p: (v ^ y).bit_count() for p, v in answers.items()} for y in target]
        assert all(errors[j][p] <= costs[j][p] for p in paths for j in (0, 1))
        assert all(not answers[q] & ~answers[p] for p, q in pairs)
        hindsight = min(errors[0][p]+errors[1][q] for p, q in pairs)
        worst = max(worst, hindsight)
    assert worst == opt
    return len(pairs)


if __name__ == '__main__':
    rng = Random(4201)
    total = 0
    for k in (2, 3):
        buckets = [(2*i, 2*i+1) for i in range(2*k)]
        for _ in range(50):
            total += check([rng.randrange(16) for _ in range(4*k)], buckets,
                           [rng.randrange(3) for _ in range(4*k)]) * 2**(2*k)
    print(total, 'nested pair and order combinations')
