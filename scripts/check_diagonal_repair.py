"""Exercise the five minors of one split, using full orders as test oracles."""
from random import Random

from check_boundary import greedy


def dual(rank, ground):
    return lambda a: len(a) + rank(ground - a) - rank(ground)


def contract(rank, c):
    return lambda a: rank(c | a) - rank(c)


def solve(rank, ground, order):
    answer = set()
    for x in order:
        if x in ground and rank(answer | {x}) > len(answer):
            answer.add(x)
    return answer


def cut(rank, ground, test):
    return rank(ground & test) + rank(ground - test) - rank(ground)


def check(rng, n):
    ground = set(range(n))
    order = rng.sample(range(n), n)
    dim = rng.randrange(1, n + 1)
    cols = [rng.randrange(1 << dim) for _ in ground]
    ranks = {frozenset(i for i in ground if mask >> i & 1): None
             for mask in range(1 << n)}
    for subset in ranks:
        ranks[subset] = len(greedy(cols, (), subset))
    rank = lambda a: ranks[frozenset(a)]
    optimum = solve(rank, ground, order)
    blocks = [set() for _ in range(rng.randrange(1, n + 1))]
    for x in ground:
        rng.choice(blocks).add(x)
    unions = [set()]
    for block in blocks:
        if block:
            unions += [a | block for a in unions]
    side = max(unions, key=lambda a: cut(rank, ground, a))
    k = cut(rank, ground, side)
    children = []
    fixed = [set(), set()]
    overlap = 0
    for shore in (side, ground - side):
        pools = []
        for polarity in range(2):
            local = contract(dual(rank, ground) if polarity else rank,
                             ground - shore)
            priority = order[::-1] if polarity else order
            pool = set().union(*(solve(local, b, priority)
                                 for b in blocks if b <= shore))
            pools.append(pool)
            sample = {x for x in pool if rng.randrange(2)}
            reverse = dual(local, pool)
            children.append((reverse, sample))
            sampled = solve(reverse, sample, priority[::-1])
            cheaper = set()
            for x in priority[::-1]:
                if x in pool and reverse(cheaper | {x}) == reverse(cheaper):
                    fixed[polarity].add(x)
                if x in sampled:
                    cheaper.add(x)
        assert sum(map(len, pools)) <= len(shore)
        assert len(shore) - k <= sum(map(len, pools))
        overlap += len(pools[0] & pools[1])

    yes, no = fixed
    assert yes <= optimum and no.isdisjoint(optimum)
    residual = ground - yes - no
    rest = contract(rank, yes)
    children.append((rest, residual))
    assert yes | solve(rest, residual, order) == optimum
    for test in ranks:
        budget = cut(rank, ground, test)
        charges = [cut(r, g, test) for r, g in children]
        assert charges[0] + charges[3] <= budget
        assert charges[1] + charges[2] <= budget
        assert charges[4] <= budget
    return overlap, len(ranks)


if __name__ == "__main__":
    rng = Random(912)
    cases = [check(rng, rng.randint(2, 9)) for _ in range(1000)]
    overlaps = sum(x > 0 for x, _ in cases)
    assert overlaps > 0
    print(len(cases), "splits,", overlaps, "with overlap,", sum(t for _, t in cases),
          "test cuts")
