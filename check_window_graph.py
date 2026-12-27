"""Check connectivity sparsification for every pair of prefix cutoffs.

Row i and column j are distinct vertices, encoded by i and ~j.
The prefix orders are permutations of the labels on their shores.
"""
from itertools import product
from math import prod


def essential(edges, rows, cols):
    """Test each edge for being a bridge in its smallest rectangle."""
    r = {v: i for i, v in enumerate(rows)}
    c = {v: j for j, v in enumerate(cols)}
    keep = set()
    for i, j in edges:
        adj = {}
        for x, y in edges:
            if r[x] <= r[i] and c[y] <= c[j] and (x, y) != (i, j):
                adj.setdefault(x, []).append(~y)
                adj.setdefault(~y, []).append(x)
        seen = {i}
        todo = [i]
        while todo:
            for v in adj.get(todo.pop(), ()):
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        if ~j not in seen:
            keep.add((i, j))
    return keep


def components(edges, nr, nc):
    """Compute the partition independently by merging sets."""
    parts = {frozenset([v]) for v in range(-nc, nr)}
    for i, j in edges:
        if i < nr and j < nc:
            touching = {p for p in parts if i in p or ~j in p}
            parts -= touching
            parts.add(frozenset.union(*touching))
    return parts


def exhaustive():
    # All labelled graphs in the natural orders also cover all permutations
    # by relabelling. Empty prefixes have no edges, so omit those tests.
    pairs = list(product(range(3), repeat=2))
    graphs = [{e for k, e in enumerate(pairs) if mask >> k & 1}
              for mask in range(1 << len(pairs))]
    signatures = [[components(g, r, c) for r, c in product(range(1, 4), repeat=2)]
                  for g in graphs]
    checked = 0
    for g, sig in zip(graphs, signatures):
        keep = essential(g, range(3), range(3))
        assert 4 ** len(keep) <= prod(len(p) ** len(p) for p in sig[-1])
        for h, other in zip(graphs, signatures):
            if h <= g:
                assert (sig == other) == (keep <= h), (g, h, keep)
                checked += 1
    assert checked == 3 ** 9
    print(len(graphs), 'graphs and', checked, 'subgraph tests passed')


def powers():
    for h in range(7):
        m = 2 ** h
        edges = {(i, m - 2 ** k - i) for k in range(h + 1)
                 for i in range(m - 2 ** k + 1)}
        assert len(edges) == m * (h - 1) + h + 2
        assert essential(edges, range(m), range(m)) == edges
        assert 4 ** len(edges) <= (2 * m) ** (2 * m)
    print('All edges essential for h = 0 through 6')


def collision():
    grid = ['###...', '..####', '..###.', '#.###.', '.####.', '.###.#']
    edges = {(i, j) for i, j in product(range(6), repeat=2) if grid[i][j] == '#'}

    def degrees(g):
        return tuple(sum(e[s] == v for e in g) for s, v in product(range(2), range(6)))

    a, b = [essential(edges, list(map(int, p)), list(map(int, q)))
            for p, q in [('215043', '405231'), ('230514', '054231')]]
    assert a - b == {(0, 2), (5, 1)}
    assert b - a == {(0, 1), (5, 2)}
    assert degrees(a) == degrees(b)
    print('Distinct skeletons with common labelled degrees', degrees(a))


if __name__ == '__main__':
    exhaustive()
    powers()
    collision()
