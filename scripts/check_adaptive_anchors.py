"""Check adaptive and fixed membership-query radii on one graphic matroid."""
from functools import cache
from itertools import combinations

# The coordinates of each edge in the path tree 01,12,23.
edges = (1, 2, 4, 1, 3, 6)  # a,b,c,d,e,f are 01,12,23,01,02,13.
labels = range(len(edges))


def independent(triple):
    span = {0}
    for i in triple:
        if edges[i] in span:
            return False
        span |= {x ^ edges[i] for x in span}
    return True


bases = tuple(sum(1 << i for i in t) for t in combinations(labels, 3) if independent(t))


@cache
def radius(family):
    return max((a & ~b).bit_count() for a in family for b in family)


def fixed(k):
    # Each query set partitions the bases by their membership answers.
    return min(max((a & ~b).bit_count() for a in bases for b in bases
                   if all(not (a ^ b) & (1 << i) for i in queries))
               for queries in combinations(labels, k))


def split(family, i):
    return tuple(tuple(b for b in family if (b >> i) & 1 == bit) for bit in (0, 1))


@cache
def adaptive(family, k):
    if k == 0 or len(family) == 1:
        return radius(family)
    return min(max(adaptive(left, k-1), adaptive(right, k-1))
               for i in labels for left, right in [split(family, i)] if left and right)


if __name__ == '__main__':
    assert len(bases) == 13 and 7 in bases and 56 in bases
    static = [fixed(k) for k in range(7)]
    dynamic = [adaptive(bases, k) for k in range(7)]
    print('Fixed:', static, 'Adaptive:', dynamic)
    assert static == [3, 2, 2, 1, 1, 0, 0]
    assert dynamic == [3, 2, 1, 1, 1, 0, 0]
    for bit, family in enumerate(split(bases, 1)):
        # After b=0 ask a, after b=1 ask c.
        for leaf in split(family, 2 * bit):
            assert radius(leaf) == 1
    # On t disjoint copies the fixed bounds add to at least (5t-budget)/2.
    assert all(2 * cost >= 5-k for k, cost in enumerate(static))
