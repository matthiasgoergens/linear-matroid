"""Check the entire small-minor reduction, including nonzero repair errors."""
from random import Random
from check_boundary import greedy
from check_batch_repair import scan
from local_release import batch, partition


def main():
    rng = Random(72139)
    runs = errors = 0
    for i in range(180):
        q = rng.randint(4, 11)
        basis = set(range(q))
        ground = set(range(2*q))
        cols = [1 << x for x in range(q)] + [rng.randrange(1 << q) for _ in basis]
        if i % 3:
            rank = lambda a: len(greedy(cols, (), a))
        else:
            rank = lambda a: min(q, len(a))
        seq = rng.sample(list(ground), len(ground))
        if i % 2:
            seq.sort(key=basis.__contains__)
        order = lambda a: sorted(a, key=seq.index)
        least = lambda sets: [min(s, key=seq.index) for s in sets]
        greatest = lambda sets: [max(s, key=seq.index) for s in sets]
        sizes = []

        def solve(minor, domain):
            pred = scan(minor, set(), order(domain))
            sizes.append((len(domain), len(pred)))
            return pred

        args = order, least, greatest, rng, solve
        for random_partition in (True, False):
            sizes.clear()
            if random_partition:
                blocks, ans = partition(rank, ground, basis, *args)
            else:
                blocks = [set(), set(), set()]
                for x in basis:
                    rng.choice(blocks[:2]).add(x)
                train = {x for x in basis if not rng.randrange(8)}
                ans = batch(rank, ground, basis, blocks, train, 2, *args)
            assert sum(a for a, _ in sizes) <= 2*q
            errors += q - sum(b for _, b in sizes)
            assert ans == [scan(rank, basis-t, seq) for t in blocks]
            def oracle(minor, domain):
                return scan(minor, set(), order(domain))
            shrink = (lambda x, y: seq.index(x) < seq.index(y), 2)
            if random_partition:
                groups, exact = partition(rank, ground, basis, *args[:-1], oracle,
                                          shrink=shrink)
                assert exact == [scan(rank, basis-t, seq) for t in groups]
            else:
                assert ans == batch(rank, ground, basis, blocks, train, 2,
                                    *args[:-1], oracle, shrink=shrink)
            runs += 1
    assert errors > 0
    print(runs, 'exact batches with both solvers,', errors, 'missing rank units repaired')


if __name__ == '__main__':
    main()
