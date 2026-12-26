"""Stable endpoint pairs vs all reciprocal improving pivot sequences."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random
from check_rank_profile import greedy, profile, scan, vamos


def check(cols, order, B):
    B = frozenset(B)
    pos = order.index
    stats = Counter(instances=1)

    @lru_cache(None)
    def value(S):
        return vamos(S) if cols is None else len(greedy(cols, (), S))

    def rank(S):
        return value(frozenset(S))

    # Enumerating U suffices as X is then uniquely determined.
    stable = set()
    for k in range(len(B)+1):
        for rows in combinations(B, k):
            U = frozenset(rows)
            X = frozenset(scan(rank, B-U, order) - B)
            displaced = B - scan(rank, set(), [x for x in order if x in B | X])
            if U == displaced:
                assert len(U) == len(X)
                stable.add((U, X))
    for (U, X), (V, Y) in combinations(stable, 2):
        assert (U | V, X | Y) in stable
        assert (U & V, X & Y) in stable
        stats['incomparable'] += not (U <= V or V <= U)

    # Explore the actual exchange graph of each contracted minor, without
    # using the profile to infer which pivots are available.
    outsiders = [x for x in order if x not in B]
    rows = [x for x in reversed(order) if x in B]
    original = profile(rank, set(), outsiders, rows)
    empty = frozenset()
    reached = {(empty, empty)}
    stack = [(empty, empty)]
    while stack:
        U, X = stack.pop()
        left = [x for x in outsiders if x not in X]
        right = [b for b in rows if b not in U]
        dropped = {(x, b) for x, b in original if b in U}
        assert {x for x, b in dropped} == X and len(dropped) == len(U)
        assert all(pos(x) < pos(b) for x, b in dropped)
        assert profile(rank, X, left, right) == original - dropped
        assert profile(rank, B-U, [x for x in outsiders if x in X],
                       [b for b in rows if b in U]) == dropped
        # Without contracting X, compare only the improving dots.
        new = (B-U) | X
        after = profile(rank, set(), [x for x in order if x not in new],
                        [b for b in reversed(order) if b in new])
        assert {(x,b) for x,b in after if pos(x) < pos(b)} == {
            (x,b) for x,b in original-dropped if pos(x) < pos(b)}
        E = {(x, b) for x in left for b in right
             if rank(X | ((B-U)-{b}) | {x}) == len(B)}
        for x, b in E:
            if pos(x) >= pos(b):
                continue
            if any((y == x and pos(c) > pos(b)) or
                   (c == b and pos(y) < pos(x)) for y, c in E):
                continue
            assert (x, b) in original
            stats['transitions'] += 1
            pair = U | {b}, X | {x}
            if pair not in reached:
                reached.add(pair)
                stack.append(pair)
    assert stable == reached, (cols, order, B, stable-reached, reached-stable)
    stats['stable'] = len(stable)
    return stats


if __name__ == '__main__':
    total = Counter()
    # All binary presentations on five ordered elements with the displayed
    # basis represented by unit columns, ranks one through four.
    for r in range(1, 5):
        for B in combinations(range(5), r):
            for extras in product(range(1 << r), repeat=5-r):
                it = iter(extras)
                cols = [1 << B.index(i) if i in B else next(it) for i in range(5)]
                total.update(check(cols, list(range(5)), B))
    rng = Random(28301)
    for _ in range(2000):
        n = rng.randrange(5, 13)
        cols = [rng.getrandbits(n//2) for _ in range(n)]
        B = greedy(cols, (), rng.sample(range(n), n))
        total.update(check(cols, rng.sample(range(n), n), B))
    for _ in range(1000):
        B = scan(vamos, set(), rng.sample(range(8), 8))
        total.update(check(None, rng.sample(range(8), 8), B))
    assert total['incomparable']
    print(dict(total))
