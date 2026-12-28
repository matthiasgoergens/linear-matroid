"""Check the binary tree minor embedding. Run python3 -B scripts/check_tree_embedding.py.

All matrices use integer columns, with bit i for row i. A leaf holds a
pair of coordinates. Every chosen row and column uses the first coordinate
of its leaf. The test includes zero rows, zero columns and empty matrices.
"""

from itertools import permutations
from random import Random


def power_of_two(n):
    return 1 << (n - 1).bit_length()


def pack(widths):
    """Pack disjoint dyadic blocks, each returned as (first leaf, width)."""
    blocks = [None] * len(widths)
    used = 0
    for i in sorted(range(len(widths)), key=widths.__getitem__, reverse=True):
        width = widths[i]
        assert used % width == 0
        blocks[i] = (used, width)
        used += width
    return blocks, used


def complete(half, offset, assigned):
    """Complete a mapping of opposite leaves to internal dyadic nodes."""
    nodes = {(i, width) for h in range(1, half.bit_length())
             for width in (1 << h,) for i in range(0, half, width)}
    assert len(set(assigned.values())) == len(assigned)
    assert set(assigned.values()) <= nodes
    free = sorted(set(range(half)) - assigned.keys())
    assert len(free) == half - len(assigned)
    unused = sorted(nodes - set(assigned.values()))
    assert len(free) == 1 + len(unused)
    assigned.update(zip(free, unused))
    for leaf, (start, width) in assigned.items():
        yield offset + leaf, (half - offset + start, width)


def embed(r, cols):
    """Return T, the selected rows i,u and the selected columns j,v."""
    c = len(cols)
    assert all(0 <= col < 1 << r for col in cols)
    edges = [(i, j) for j, col in enumerate(cols) for i in range(r) if col >> i & 1]
    m = len(edges)
    row_degree = [0] * r
    for i, _ in edges:
        row_degree[i] += 1
    left, end_l = pack([power_of_two(max(2, x.bit_count())) for x in cols] + [2] * m)
    right, end_r = pack([power_of_two(max(4, 2*d)) for d in row_degree])
    half = power_of_two(max(1, end_l + r, end_r + c))
    assert half <= 8 * max(1, r + c + m)

    # Coordinates local to each half. Assignments point to the other half.
    rows = list(range(end_l, end_l + r))
    columns = list(range(end_r, end_r + c))
    to_right = dict(zip(rows, right))
    to_left = dict(zip(columns, left[:c]))
    next_u = [a for a, _ in left[:c]]
    next_v = [a for a, _ in right]
    for e, (i, j) in enumerate(edges):
        u, v = next_u[j], next_v[i]
        next_u[j] += 1
        next_v[i] += 2
        rows.append(u)
        columns.append(v)
        to_right[u] = (v, 2)
        to_left[v] = left[c+e]

    # Form the entire symmetric union, including all unused nodes.
    n = 4 * half
    matrix = [1 << i for i in range(n)]
    assignment = dict(complete(half, 0, to_right))
    assignment.update(complete(half, half, to_left))
    assert len(assignment) == 2 * half - 2
    mutual = 0
    for leaf, (start, width) in assignment.items():
        pair = 3 << (2 * leaf)
        support = ((1 << (2 * width)) - 1) << (2 * start)
        for j in (2 * leaf, 2 * leaf + 1):
            matrix[j] |= support
        for other in range(start, start + width):
            i = 2 * other
            matrix[i] |= pair
            matrix[i+1] |= pair
            if other in assignment and leaf < other:
                a, w = assignment[other]
                mutual += int(a <= leaf < a+w)
    assert mutual <= 4 * half
    return matrix, [2*i for i in rows], [2*(half+j) for j in columns], edges


def greedy(columns, order, frozen=()):
    pivots = {}

    def insert(x):
        while x:
            p = x.bit_length()
            if p not in pivots:
                pivots[p] = x
                return True
            x ^= pivots[p]
        return False

    for x in frozen:
        assert insert(x)
    return tuple(i for i in order if insert(columns[i]))


def check(r, cols, orders):
    matrix, rows, columns, edges = embed(r, cols)
    c = len(cols)

    # Contract unselected identity labels. Retain just the indicated T columns.
    sub = [sum(((matrix[j] >> i) & 1) << t for t, i in enumerate(rows))
           for j in columns]
    assert sub[c:] == [(1 << i) | (1 << (r+e)) for e, (i, _) in enumerate(edges)]
    assert sub[:c] == [sum(1 << (r+e) for e, (_, k) in enumerate(edges) if k == j)
                       for j in range(c)]

    # Contract the v columns by clearing each auxiliary pivot.
    reduced = sub[:c]
    for e, (_, j) in enumerate(edges):
        reduced[j] ^= sub[c+e]
    assert reduced == cols
    identity = [1 << i for i in range(r)]
    assert len(greedy(matrix, range(len(matrix)))) == len(matrix)
    for order in orders:
        expected = greedy(identity + cols, order)
        got = greedy(identity + sub[:c], order, sub[c:])
        assert got == expected, (cols, order, got, expected)


if __name__ == '__main__':
    graphs = scans = 0
    for r in range(4):
        for c in range(4):
            orders = list(permutations(range(r+c)))
            for bits in range(1 << (r*c)):
                cols = [(bits >> (r*j)) & ((1 << r)-1) for j in range(c)]
                check(r, cols, orders)
                graphs += 1
                scans += len(orders)
    print(f'Checked {graphs:,} matrices through 3 by 3 and all {scans:,} greedy scans.')
    rng = Random(20261227)
    for _ in range(100):
        r, c = rng.randrange(1, 21), rng.randrange(1, 21)
        cols = [rng.getrandbits(r) for j in range(c)]
        check(r, cols, [rng.sample(range(r+c), r+c)])
    print('Checked 100 additional random rectangular matrices.')
