"""Enumerate all references and releases for small ordered splits."""
from itertools import combinations, product
from math import log
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy


def check(rank, order, blocks):
    ground = set(order)
    r = rank(ground)
    s = min(r, len(order) - r)
    bases = [set(b) for b in combinations(order, r) if rank(set(b)) == r]

    def local(contracted, allowed):
        ans, prev = set(), set()
        for block in blocks:
            ans |= scan(rank, prev | (contracted & set(block)),
                        [x for x in block if x in allowed - contracted])
            prev.update(block)
        return ans

    defect = [r - len(local(set(), b)) for b in bases]
    intact = defect.count(0)
    assert intact
    assert 2 * (sum(defect) / len(bases)) ** 2 <= s * log(len(bases) / intact) + 1e-10
    block_counts = 1
    prev = set()
    for block in blocks:
        inc = rank(prev | set(block)) - rank(prev)
        block_counts *= sum(rank(prev | set(sub)) == rank(prev) + inc
                            for sub in combinations(block, inc))
        prev.update(block)
    assert block_counts == intact

    for b, d in zip(bases, defect):
        left = right = 0
        for free in product((False, True), repeat=len(order)):
            active = {x for x in order if free[x]}
            c, u = b - active, b | active
            f = scan(rank, c, [x for x in order if x in active])
            h = local(c, u)
            left = max(left, len(f - h))
            right = max(right, len(h - f))
        assert left == right == d
    return len(bases) * (1 << len(order))


if __name__ == '__main__':
    rng = Random(333)
    total = 0
    for i in range(42):
        n = 8 if i < 4 else rng.randint(2, 7)
        cols = [rng.getrandbits(rng.randrange(n + 1)) for _ in range(n)]
        rank = vamos if i < 4 else lambda s: len(greedy(cols, (), s))
        order = rng.sample(range(n), n)
        blocks = [[]]
        for x in order:
            if blocks[-1] and rng.randrange(2):
                blocks.append([])
            blocks[-1].append(x)
        total += check(rank, order, blocks)
    print(f'{total} reference/release combinations passed on 42 binary and Vámos splits')
