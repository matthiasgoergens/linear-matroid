"""Exercise the row and column sampling steps even on tiny tables."""
from itertools import permutations, product
from random import Random
from row_split import refine
from table_sample import sampled_split


def check(rows, order, rng):
    pos = {x: i for i, x in enumerate(order)}

    def least(batch):
        return [min(s, key=pos.get) for s in batch]

    def greatest(batch):
        return [max(s, key=pos.get) for s in batch]

    expected = refine(rows, order)
    got = sampled_split(rows, sorted(order), least, greatest, rng, base=2,
                        schedule=lambda k: (rng.randrange(1, 6), rng.randrange(1, 7),
                                            rng.randrange(1, k)))
    assert got == expected, (rows, order, got, expected)


if __name__ == '__main__':
    rng = Random(39276)
    for bits in product(range(2), repeat=12):
        rows = [bits[i:i+3] for i in range(0, 12, 3)]
        for p in permutations(range(3)):
            check(rows, p, rng)
    for _ in range(2000):
        n, m = rng.randrange(50), rng.randrange(30)
        order = rng.sample(range(m), m)
        rows = [[rng.randrange(2+x%4) for x in range(m)] for _ in range(n)]
        check(rows, order, rng)
    for n in range(3, 75):
        check([[int(i == j) for i in range(n)] for j in range(n)], rng.sample(range(n), n), rng)
    print('24576 small binary cases, 2000 random tables and 72 indicator tables passed')
