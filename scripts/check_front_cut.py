"""Exhaustive cuts and starting orders on small instances, plus a four-chain law."""
from collections import Counter
from itertools import permutations, product
from random import Random

from check_range_cube import greedy


def check(cols, pred):
    n = len(cols)
    labels = range(n)
    masks = range(1 << n)
    full = len(masks) - 1
    rank = [greedy([i for i in labels if s >> i & 1], cols).bit_count() for s in masks]
    count = 0
    for order in permutations(labels):
        pos = list(map(order.index, labels))
        last = [max((pos[i] for i in labels if s >> i & 1), default=-1) for s in pred]
        if any(last[i] >= pos[i] for i in labels):
            continue
        count += 1
        old = greedy(order, cols)
        flags = [0] * len(masks)
        prefix = 0
        for y in order:
            if old >> y & 1:
                front = sum(1 << i for i in labels if i != y and not pred[i] & ~prefix)
                for s in masks:
                    t = prefix | (front & s)
                    if rank[t] == rank[t | (1 << y)]:
                        flags[s] |= 1 << y
            prefix |= 1 << y

        def advance(s):
            def key(i):
                return (2 * last[i] + 1 if s >> i & 1 else 2 * pos[i], pos[i])
            return greedy(sorted(labels, key=key), cols)

        result = list(map(advance, masks))
        gains = result[full ^ old] & ~old
        victims = old & ~result[gains]
        assert victims.bit_count() == gains.bit_count()
        for s in masks:
            assert (old ^ result[s]) & ~s == flags[s] & ~s
            lost = old & ~result[s & gains]
            assert lost.bit_count() == (s & gains).bit_count()
            assert not lost & ~(victims & flags[s])
            sides = (s, full ^ s)
            errors = sum(((flags[t] ^ t) & victims).bit_count() for t in sides)
            delta = (result[s] & s).bit_count() - (result[full ^ s] & s).bit_count()
            assert errors <= 2 * delta
    return count


def four_chains():
    def transform(x):
        return x ^ (15 if x.bit_count() % 2 else 0)
    law = [(x, y, z, transform(x ^ y ^ z)) for x, y, z in product(range(16), repeat=3)]
    assert {tuple(v ^ 15 for v in row) for row in law} == set(law)
    for i in range(4):
        assert len({row[:i] + row[i+1:] for row in law}) == len(law)
    for indices in product(range(4), repeat=4):
        table = Counter(tuple(v >> j & 1 for v, j in zip(row, indices)) for row in law)
        assert len(table) == 16 and set(table.values()) == {256}
    sizes = [s for s in product(range(9), repeat=4) if sum(s) == 16]
    prefix = [[k//2 + (k % 2) * (v >> (k//2) & 1) for k in range(9)] for v in range(16)]
    ranges = Counter()
    for row in law:
        a, b, c, d = (prefix[v] for v in row)
        values = [a[i]+b[j]+c[k]+d[l] for i, j, k, l in sizes]
        ranges[max(values)-min(values)] += 1
    assert max(ranges) <= 4
    return ranges


if __name__ == '__main__':
    rng = Random(441)
    orders = 0
    for _ in range(100):
        pred = []
        for i in range(5):
            s = rng.randrange(1 << i)
            for j in range(i):
                if s >> j & 1:
                    s |= pred[j]
            pred.append(s)
        orders += check([rng.randrange(8) for _ in pred], pred)
    print(orders, 'orders with all cuts')
    print('four-chain ranges', four_chains())
