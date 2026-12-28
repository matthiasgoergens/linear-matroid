"""Arbitrary induced possible-exchange graphs on isolated target labels.

Run python3 -B scripts/check_induced_graph.py. Edge columns use reduced binary
incidence vectors. Bit 0 is the second hub and the first hub is omitted.
"""
from itertools import combinations
from random import Random

from check_boundary import greedy
from check_link import graph


def instance(k, edges, trees=False):
    """Use one selector pair per nonempty forward star of the complement."""
    stars = []
    for i in range(k):
        missing = {j for j in range(i+1, k) if (i, j) not in edges}
        if missing:
            stars.append((i, missing))
    m = k + max(len(stars), 2 if trees else 0)
    left = [1 << (i+1) for i in range(m)]
    cols = left + [x ^ 1 for x in left]
    pred = [set() for _ in cols]
    for s, (i, missing) in enumerate(stars, k):
        pred[m+i].add(s)
        for j in missing:
            pred[m+j].add(m+s)
    if trees:
        cols.extend([1, left[k] ^ left[k+1]])
        pred.extend([set(), set()])
        a = (set(range(m)) - {k}) | {m+k, 2*m}
        b = set(range(len(cols))) - a
        assert len(a) == len(b) == m+1
        assert greedy(cols, (), a) == a and greedy(cols, (), b) == b
    assert len(set(cols)) == len(cols)
    assert all(not pred[i] and all(i not in p for p in pred) for i in range(k))
    return m, cols, pred


def exhaustive(k, edges, trees):
    _, cols, pred = instance(k, edges, trees)
    g = graph(cols, pred)
    assert {(i, j) for i, j in combinations(range(k), 2) if j in g[i]} == edges


def witnesses(k, edges, trees):
    m, cols, pred = instance(k, edges, trees)
    for i, j in combinations(range(k), 2):
        # Smallest ideal containing both gates.
        s = {m+i, m+j} | pred[m+i] | pred[m+j]
        assert all(pred[v] <= s for v in s) and not s & {i, j}
        if (i, j) in edges:
            assert greedy(cols, s, [i, j]) == {i}
            assert greedy(cols, s, [j, i]) == {j}
        else:
            # With both gates the targets are loops, also on larger ideals.
            assert not greedy(cols, s, [i, j])
            # Without its gate a target has a private coordinate.
            for v in (i, j):
                assert all(not (c & cols[v]) for t, c in enumerate(cols)
                           if t not in {v, m+v})


def main():
    cases = large = 0
    for k in range(1, 5):
        pairs = list(combinations(range(k), 2))
        for mask in range(1 << len(pairs)):
            edges = {e for t, e in enumerate(pairs) if mask >> t & 1}
            for trees in ([False, True] if k <= 3 else [False]):
                exhaustive(k, edges, trees)
                cases += 1
    rng = Random(37403)
    for k in (5, 12, 25, 48):
        for p in (0, .1, .5, .9, 1):
            edges = {e for e in combinations(range(k), 2) if rng.random() < p}
            for trees in (False, True):
                witnesses(k, edges, trees)
                large += 1
    print(cases, 'exhaustive ideal checks,', large, 'larger graph checks')


if __name__ == '__main__':
    main()
