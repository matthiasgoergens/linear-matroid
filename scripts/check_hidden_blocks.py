"""Exhaust the hidden-bit construction for d=3 with independent child splits."""
from itertools import product
from check_boundary import greedy


def partitions(base, free):
    if len(free) == 1:
        return [[(base, base | free[0])]]
    result = []
    for bit in free:
        rest = [x for x in free if x != bit]
        for left, right in product(partitions(base, rest), partitions(base | bit, rest)):
            result.append(left + right)
    return result


def check():
    cols = {}
    for i in range(8):
        cols['a', i] = 1 << i
        cols['b', i] = sum(1 << j for j in range(8) if i & j == j)
    count = 0
    for blocks in partitions(0, [1, 2, 4]):
        for coins in product([0, 1], repeat=4):
            order = []
            winners = set()
            for (s, t), bit in zip(blocks, coins):
                a, b = ('a', s), ('b', t)
                order.extend([('a', t), *([b, a] if bit else [a, b]), ('b', s)])
                winners.update([('a', t), b if bit else a])
            assert greedy(cols, (), order) == winners
            assert all(order.index(('a', i)) < order.index(('b', i)) for i in range(8))
            count += 1
    print(count, 'hidden-bit orders passed')


if __name__ == '__main__':
    check()
