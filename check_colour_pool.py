"""Check colour pooling by direct rank scans, with no comparison accounting."""
from itertools import permutations
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_exchange_boundary import subsets


def check(rank, layout, order, q):
    n = len(layout)
    E = frozenset(layout)
    B = frozenset(scan(rank, frozenset(), layout))
    X = E - B
    block = {x: i*q//n for i, x in enumerate(layout)}

    def solve(U, W):
        return scan(rank, B-U, [x for x in order if x in (B & U) | W])

    pool = set()
    bill = 0
    for bit in range((q-1).bit_length()):
        for side in (0, 1):
            A = {x for x in E if (block[x] >> bit) % 2 == side}
            G = (B-A) | solve(A, X-A)
            pool.update(G-B)
            area = sum(i*((x in G)-(x in B)) for i, x in enumerate(layout))
            runs = sum((x in A) != (y in A) for x, y in zip(layout, layout[1:]))
            assert len(G-B)**2 <= runs*area
            bill += len(G-B)
    for i in range(q):
        U = frozenset(x for x in E if block[x] == i)
        short = scan(rank, B-U, [x for x in order if x in pool-U])
        assert len(short) <= len(U & B)
        for rows in subsets(B & U):
            for internal in subsets(X & U):
                full = solve(rows, (X-U) | internal)
                assert (full-U) <= pool
                assert full == solve(rows, short | internal)
    return bill, len(pool)


if __name__ == '__main__':
    rng = Random(4601)
    total = repeat = 0
    for a in range(64):
        cols = [1, 2, 4, a & 7, a >> 3]
        table = {U: len(greedy(cols, (), U)) for U in subsets(range(5))}
        for order in permutations(range(5)):
            bill, size = check(table.__getitem__, rng.sample(range(5), 5), order, 1+total%5)
            repeat += bill > size
            total += 1
    for _ in range(200):
        bill, size = check(vamos, rng.sample(range(8), 8), rng.sample(range(8), 8),
                           rng.randint(1, 8))
        repeat += bill > size
        total += 1
    print(total, 'instances,', repeat, 'with repeated winners')
