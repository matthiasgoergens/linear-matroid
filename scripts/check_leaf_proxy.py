"""Leaf transfer on binary proxies, and tight loss for grouped releases."""
from itertools import product
from random import Random
from check_release_screen import greedy, subsets


def check(cols, order, r, delta):
    ground = frozenset(order)
    b = frozenset(range(r))
    parts = subsets(b)
    proxy = [a ^ d for a, d in zip(cols, delta)]
    d = len(greedy(delta, order, set(), ground))
    actual = {s: greedy(cols, order, b-s, ground) for s in parts}
    ideal = {s: greedy(proxy, order, b-s, ground) for s in parts}
    assert all(len(ideal[s]-actual[s]) <= d for s in parts)
    strict = 0
    for h in (1, 2):
        # All proper leaves of size r-1 cover the short witnesses.
        leaves = [s for s in parts if len(s) == r-1]
        wanted = set().union(*(ideal[s] for s in parts if len(s) <= h))
        got = set().union(*(actual[s] for s in leaves))
        assert len(wanted-got) <= d*len(leaves)
        strict += bool(wanted-got)
    return strict


def tight(groups, width):
    r = groups*width
    rows = frozenset(range(r))
    cols = [1 << i for i in rows] + [(1 << r)-1] + [1 << i for i in rows]
    order = [*range(r, 2*r+1), *range(r)]
    ground = set(order)
    leaves = [set(range(i, i+width)) for i in range(0, r, width)]
    want = set(range(r+1, 2*r+1))
    got = set().union(*(greedy(cols, order, rows-s, ground) for s in leaves))
    assert len(want-got) == groups


if __name__ == '__main__':
    rng = Random(85)
    cases = misses = 0
    for extra in product(range(8), repeat=3):
        cols = [1, 2, 4, *extra]
        order = list(range(len(cols)))
        rng.shuffle(order)
        for z in range(1, 8):
            delta = [rng.choice((0, z)) for _ in cols]
            misses += check(cols, order, 3, delta)
            cases += 1
    for g, w in ((2, 3), (3, 3), (4, 3)):
        tight(g, w)
    print(cases, 'binary instances,', misses, 'positive losses, 3 tight partitions')
