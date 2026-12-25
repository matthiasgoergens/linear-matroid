"""Exercise common filtering against direct greedy on the same orders."""
from random import Random
from check_boundary import greedy
from cross_release import partition, pooled


def main():
    rng = Random(202621)
    runs = 0
    for _ in range(200):
        q = rng.randrange(1, 12)
        columns = [1 << i for i in range(q)]
        columns += [rng.randrange(1 << q) for _ in range(rng.randrange(2*q+1))]
        basis = set(range(q))
        ground = set(range(len(columns)))
        perm = rng.sample(list(ground), len(ground))
        order = lambda keys: sorted(keys, key=perm.index)
        least = lambda batch: [min(g, key=perm.index) for g in batch]
        greatest = lambda batch: [max(g, key=perm.index) for g in batch]
        rank = lambda a: len(greedy(columns, set(), a))
        pool, blocks, answers = partition(rank, ground, basis, order, least, greatest, rng)
        assert pool <= greedy(columns, set(), perm)
        assert set.union(*blocks) == basis and sum(map(len, blocks)) == q
        for t, ans in zip(blocks, answers, strict=True):
            assert ans == greedy(columns, basis-t, perm)
            runs += 1
        # Also check arbitrary correlated contractions and inaccurate pools.
        fixed = [{x for x in ground if rng.randrange(4) == 0} for _ in range(7)]
        arbitrary = {x for x in ground if rng.randrange(3) == 0}
        results = pooled(rank, ground, fixed, arbitrary, 4, order, greatest, rng)
        for c, ans in zip(fixed, results, strict=True):
            assert ans == greedy(columns, c, perm)
            runs += 1
    print('passed', runs, 'projections and arbitrary contractions')


if __name__ == '__main__':
    main()
