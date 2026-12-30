"""Check every directed rounding branch at four-label quarter-grid points
and all-half starts on labelled binary rank-three two-base matroids.
Labels are bit masks with the cheapest bit first. Scores use units of 1/n.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

from check_face_flow import families
from check_reservation_paths import families as binary


def check_family(n, r, bases, starts, stats):
    """Use units of 1/n, with labels in increasing order of price."""
    bits = [1 << i for i in range(n)]
    sets = range(1 << n)
    rank = [max((x & b).bit_count() for b in bases) for x in sets]

    def sums(weights):
        return [sum(w for i, w in zip(bits, weights) if i & x) for x in sets]

    @lru_cache(None)
    def inspect(c):
        mass = sums(c)
        slack = [n*rank[x] - mass[x] for x in sets]
        if min(slack) < 0:
            return None
        stats['points'] += 1
        tight = [x for x in sets if not slack[x]]
        arcs = [(i, j) for i in bits for j in bits if i > j
                and all(not x & j or x & i for x in tight)]
        successors = [sum({j for i, j in arcs if i & z}) for z in sets]
        donor = sums([min(t, n-r) for t in c])
        recipient = sums([min(n-t, r) for t in c])
        scores = [donor[z] - recipient[successors[z]] for z in sets]
        best = max(scores)
        if all(t in (0, n) for t in c):
            stats['integral'] += 1
            return scores, best, best

        children = []
        for i, j in arcs:
            if any(x & i and not x & j for x in tight):
                continue
            step = min(slack[x] for x in sets if x & j and not x & i)
            child = tuple(t + step*((k == j) - (k == i)) for k, t in zip(bits, c))
            assert 0 < step and min(child) >= 0 and max(child) <= n
            new, low, high = inspect(child)
            for z in sets:
                assert new[z | successors[z]] >= scores[z]
            assert max(new) >= best
            stats['moves'] += 1
            children.append((low, high))
        assert children
        low = min(t[0] for t in children)
        high = max(t[1] for t in children)
        if best < low:
            stats['strict'] += 1
            if stats['strict'] == 1:
                print('strict', n, sorted(bases), c, best, low, high)
            if all(2*t == n for t in c):
                stats['half_strict'] += 1
                if stats['half_strict'] == 1:
                    print('half strict', n, sorted(bases), c, best, low, high)
        return scores, low, high

    for c in starts:
        result = inspect(c)
        if (result and all(2*t == n for t in c)
                and all(2*rank[x] > x.bit_count() for x in range(1, (1 << n)-1))):
            stats['strict_dense_half'] += 1
            if result[2] < r*(n-r):
                stats['unreachable'] += 1
                if stats['unreachable'] == 1:
                    print('unreachable', n, sorted(bases), c, result[1:])


def check():
    n = 4
    bits = [1 << i for i in range(n)]
    stats = Counter()
    for r in range(n+1):
        starts = [c for c in product(range(n+1), repeat=n) if sum(c) == n*r]
        for bases in families(bits, range(1 << n), r):
            stats['matroids'] += 1
            check_family(n, r, bases, starts, stats)
    assert stats == Counter(matroids=68, points=936, moves=1440, integral=168,
                            strict=320, strict_dense_half=1)
    print(stats)
    stats = Counter()
    for bases in sorted(binary(), key=sorted):
        if any((63 ^ b) in bases for b in bases):
            stats['matroids'] += 1
            check_family(6, 3, bases, [(3,)*6], stats)
    assert stats == Counter(matroids=405, points=4076, moves=6330, integral=491,
                            strict=315, half_strict=44, strict_dense_half=30)
    print(stats)


if __name__ == '__main__':
    check()
