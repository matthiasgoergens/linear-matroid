"""Regression for binary four-row projection unions via simultaneous splits.

Bits run from cheapest (low) to dearest (high). The split and closest-row
oracles here see the order directly. This checks the combinatorial reduction,
not the comparison count of implementing those oracles.
"""
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from operator import xor
from random import Random


def first_bit(mask, width):
    return (mask & -mask).bit_length() - 1 if mask else width


def brute(rows, width):
    # Use indices with multiplicity, no sentinel and all four subset sizes.
    out = set()
    for size in range(1, 5):
        for group in combinations(rows, size):
            value = reduce(xor, group)
            if value:
                out.add(first_bit(value, width))
    return out


def via_splits(rows, width, counts, reverse_ties=False):
    pool = sorted(set(rows) | {0})
    out = {first_bit(a ^ b, width) for a, b in combinations(pool, 2)}
    pairs = out.copy()
    explicit = pairs.copy()
    hybrid = pairs.copy()
    for z in pairs:
        classes = defaultdict(lambda: ([], []))
        for v in pool:
            classes[v % (1 << z)][(v >> z) & 1].append(v)
        splits = [children for children in classes.values() if all(children)]
        if len(splits) < 2:
            continue
        vectors = {a ^ b for lo, hi in splits for a, b in product(lo, hi)}
        added = {first_bit(a ^ b, width) for a, b in combinations(vectors, 2)}
        explicit.update(added)
        cost = 0
        local = set()
        for left, right in combinations(splits, 2):
            parts = left + right
            if reverse_ties:
                parts = parts[::-1]
            a, b, c, d = sorted(parts, key=len)
            cost += len(a)*len(b)*len(c)
            counts["splits"] += 1
            counts["ties"] += len(c) == len(d)
            for i, j, k in product(a, b, c):
                query = i ^ j ^ k
                best = max(first_bit(query ^ v, width) for v in pool)
                assert best > z
                counts["queries"] += 1
                counts["exact"] += best == width
                if best < width:
                    local.add(best)
        out.update(local)
        price = sum(len(lo)*len(hi) for lo, hi in splits)
        hybrid.update(added if price <= cost else local)
        if not reverse_ties:
            counts["explicit" if price <= cost else "implicit"] += 1
    assert explicit == hybrid == out
    counts["extra"] += len(out - pairs)
    return out


def check(rows, width, counts):
    expected = brute(rows, width)
    for reverse in (False, True):
        got = via_splits(rows, width, counts, reverse)
        assert got == expected, (rows, width, reverse, got, expected)
    counts["tables"] += 1


if __name__ == "__main__":
    exhaustive, random = Counter(), Counter()
    for width in range(4):
        for n in range(7):
            for rows in combinations_with_replacement(range(1 << width), n):
                check(rows, width, exhaustive)
    for n in range(16):
        for rows in combinations(range(1, 16), n):
            check(rows, 4, exhaustive)
    rng = Random(842)
    for _ in range(3000):
        width = rng.randrange(1, 25)
        rows = [rng.getrandbits(width) for _ in range(rng.randrange(1, 19))]
        rows.extend(rng.choices(rows, k=rng.randrange(4)))
        check(rows, width, random)
    for name, stats in (("exhaustive", exhaustive), ("random", random)):
        assert stats["ties"] and stats["exact"] and stats["extra"]
        print(name, dict(stats))
