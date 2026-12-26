"""Check the reverse pass against the true order and audit its witnesses."""
from itertools import permutations
from random import Random
from check_free_merge import binary
from check_batch_repair import vamos
from delay_packs import bits, certify


def check(rank, order, levels):
    ground = sum(order)
    pos = {x: i for i, x in enumerate(order)}
    safe, basis, witnesses = certify(rank, ground, levels, lambda a, b: pos[a] < pos[b])
    prefix = 0
    for y in order:
        if safe & y:
            assert rank(prefix | y) == rank(prefix)
            for x in bits(basis):
                if rank((basis ^ x) | y) == rank(basis):
                    assert pos[x] < pos[y]
        prefix |= y
    for block, rows in witnesses:
        for i, (x, y) in enumerate(rows):
            assert x & ~block and y & block
            assert rank((basis ^ x) | y) == rank(basis)
            assert all(rank((basis ^ x) | z) < rank(basis) for _, z in rows[:i])
    return safe.bit_count()


if __name__ == '__main__':
    rng = Random(392)
    v = [vamos(set(i for i in range(8) if 1 << i & mask)) for mask in range(256)]
    for order in permutations(bits(255)):
        check(v.__getitem__, order, [[15, 240], [255]])
    for _ in range(1000):
        n = rng.randint(4, 11)
        r = binary([rng.randrange(1 << (n//2)) for _ in range(n)])
        labels = list(bits((1 << n)-1))
        blocks = labels[:]
        levels = []
        while len(blocks) > 1:
            rng.shuffle(blocks)
            blocks = [sum(blocks[i:i+2]) for i in range(0, len(blocks), 2)]
            levels.append(blocks)
        rng.shuffle(labels)
        check(r.__getitem__, labels, levels)
    print('40320 Vamos orders and 1000 binary layouts passed')
    n = 512
    labels = list(bits((1 << n)-1))
    levels = [[((1 << m)-1) << a for a in range(0, n, m)] for m in (32, 128, 512)]
    for name, rank in [('uniform', lambda s: min(n//2, s.bit_count())),
                       ('pairs', lambda s: ((s | (s >> 1)) & ((1 << n)-1)//3).bit_count())]:
        counts = []
        for _ in range(5):
            rng.shuffle(labels)
            counts.append(check(rank, labels, levels))
        print(name, counts, 'certified of 256')
