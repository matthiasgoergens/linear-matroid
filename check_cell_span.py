"""Check alternating cell sampling and the exact fair-coin bill.

Keys are their ranks, shared on both axes. Direct scans stand in for
the batched span primitive. This does not measure comparison counts.
"""
from functools import reduce
from itertools import product
from operator import or_
from random import Random

from binary_flag_masks import echelon


def jumps(base, cells, value):
    chosen = set()
    v = value(base)
    for cell in cells:
        w = value(base | chosen | {cell})
        if w > v:
            chosen.add(cell)
            v = w
    return chosen


def solve(rows, cols, value, rng, axis=0):
    if not rows or not cols:
        return set()
    side = (rows, cols)[axis]
    sample = {i for i in side if rng.randrange(2)}
    pilot = (rows, sample) if axis else (sample, cols)
    frozen = solve(*pilot, value, rng, 1-axis)
    result = frozen.copy()
    active = {(x, y) for x, y in product(rows, cols) if x < y}
    for i in side - sample:
        strip = {e for e in active if e[axis] == i}
        local = jumps(frozen, sorted(strip), value)
        assert value(frozen | local) == value(frozen | strip)
        result.update(local)
    assert result <= active and value(result) == value(active)
    return result


def check_bill(active, value, side, axis):
    keys = sorted(side)
    ranks = [value({e for e in active if mask >> keys.index(e[axis]) & 1})
             for mask in range(1 << len(keys))]
    added = removed = 0
    for mask, r in enumerate(ranks):
        losses = 0
        for i in range(len(keys)):
            bit = 1 << i
            if mask & bit:
                losses += r - ranks[mask ^ bit]
            else:
                added += ranks[mask | bit] - r
        assert losses <= r <= ranks[-1]
        removed += losses
    assert added == removed <= len(ranks) * ranks[-1]


def test():
    rng = Random(27392)
    for _ in range(300):
        rows = set(rng.sample(range(9), rng.randrange(1, 8)))
        cols = set(rng.sample(range(9), rng.randrange(1, 8)))
        active = {(x, y) for x, y in product(rows, cols) if x < y}
        bits = rng.randrange(1, 25)
        vectors = {e: rng.getrandbits(bits) for e in product(rows, cols)}

        def rank(cells):
            return len(echelon(vectors[e] for e in cells))

        def coverage(cells):
            return reduce(or_, (vectors[e] for e in cells), 0).bit_count()

        for value in (rank, coverage):
            check_bill(active, value, rows, 0)
            check_bill(active, value, cols, 1)
            cert = solve(rows, cols, value, rng)
            trimmed = jumps(set(), sorted(cert), value)
            assert value(trimmed) == value(active)
            if value is rank:
                assert len(trimmed) == rank(active)
    print('600 cell spans passed, including all row and column masks for each bill')


if __name__ == '__main__':
    test()
