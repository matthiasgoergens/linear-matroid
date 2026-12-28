"""Finest split from PREFIX_BLOCKS.md over GF(2), with C the unit vectors.

Integers encode columns or masks in low-to-high coordinate order. The only
weight access is less(x, y) on old column indices. The prototype uses
scans for batched extrema. See ACTIVE_SPAN.md for the comparison bound.
"""
from active_span import binary_span
from random import Random


def inverse_rows(columns):
    n = len(columns)
    rows = [(1 << (n + i)) | sum(((v >> i) & 1) << j
                                 for j, v in enumerate(columns))
            for i in range(n)]
    for i in range(n):
        k = next((j for j in range(i, n) if rows[j] >> i & 1), None)
        if k is None:
            raise ValueError("dependent columns")
        rows[i], rows[k] = rows[k], rows[i]
        for j in range(n):
            if j != i and rows[j] >> i & 1:
                rows[j] ^= rows[i]
    return [row >> n for row in rows]


def reduce_row(v, pivots):
    for i in sorted(pivots, reverse=True):
        if v >> i & 1:
            v ^= pivots[i]
    return v


def echelon(rows):
    pivots = {}
    for row in rows:
        v = reduce_row(row, pivots)
        if v:
            pivots[v.bit_length() - 1] = v
    return pivots


def finest_masks(columns, less, rng=None):
    inv = inverse_rows(columns)
    equations = binary_span(len(columns), lambda x, y: columns[x] & inv[y],
                            less, rng or Random())
    # Coordinates i,j agree on every solution iff e_i + e_j lies in the
    # equation span. Group by the cosets of unit vectors modulo that span.
    groups = {}
    for i in range(len(columns)):
        key = reduce_row(1 << i, equations)
        groups[key] = groups.get(key, 0) | (1 << i)
    return list(groups.values())


def check(columns, order):
    blocks = finest_masks(columns, lambda x, y: order.index(x) < order.index(y), Random(42))
    n = len(columns)
    full = (1 << n) - 1
    assert sum(blocks) == full and sum(b.bit_count() for b in blocks) == n
    # Test every bipartition by ranks in (M / prefix) restricted to C.
    for t in range(full + 1):
        predicted = all((b & t) in (0, b) for b in blocks)
        prefix = []

        def rank(s):
            units = [1 << i for i in range(n) if s >> i & 1]
            return len(echelon(prefix + units)) - len(prefix)

        for x in order:
            prefix.append(columns[x])
            if rank(t) + rank(t ^ full) != n - len(prefix):
                assert not predicted, (columns, order, t, blocks)
                break
        else:
            assert predicted, (columns, order, t, blocks)


if __name__ == "__main__":
    assert finest_masks([3, 15, 13, 6], int.__lt__) == [3, 12]
    rng = Random(0)
    check([], [])
    for n in range(1, 9):
        for _ in range(100):
            while True:
                cols = [rng.randrange(1 << n) for _ in range(n)]
                if len(echelon(cols)) == n:
                    break
            check(cols, rng.sample(range(n), n))
    print("All cuts checked for 800 random binary bases and the empty case.")
