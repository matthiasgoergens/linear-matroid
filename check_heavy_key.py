"""Finite checks for the separated caps and the exact signed expansion."""
from itertools import combinations
from random import Random

leaves = frozenset(range(8))
x = 8
ground = leaves | {x}
R, c = 4, 3
tests = [frozenset(i for i in leaves if (i & a).bit_count() % 2 == b)
         for a in range(1, 8) for b in (0, 1)]
assert all(len(a & b) <= 2*c-R for a, b in combinations(tests, 2))


def sets(s):
    return [frozenset(t) for j in range(len(s)+1) for t in combinations(s, j)]


def trial(caps, rng):
    def independent(s):
        return len(s) <= R and all(len(s & a) <= c for a in caps)

    family = [s for s in sets(leaves) if independent(s)]
    for s in family:
        for t in family:
            if len(s) < len(t):
                assert any(independent(s | {y}) for y in t-s)
    rank = {s: max(len(t) for t in family if t <= s) for s in sets(leaves)}
    for s in sets(ground):
        h = rank[s-{x}]
        f = R if x in s else h
        assert f == h + sum(min(t, h+(x in s))-min(t, h) for t in range(1, R+1))
    for a in tests:
        assert rank[a] == (c if a in caps else R)
        assert all(rank[a-{y}] == c for y in a)
    for _ in range(128):
        order = rng.sample(sorted(ground), len(ground))
        prefix = set()
        greedy = set()
        for y in order:
            if y == x:
                break
            if independent(greedy | {y}):
                greedy.add(y)
        first = [y for y in order if y != x][:R]
        bad = [a for a in caps if len(a & set(first)) > c]
        assert len(bad) <= 1
        if bad:
            a = bad[0]
            first = ([y for y in order if y in a][:c] +
                     [y for y in order if y in leaves-a][:R-c])
        prefix.update(order[:order.index(x)])
        assert greedy == set(first) & prefix


if __name__ == '__main__':
    rng = Random(604)
    for j in range(15):
        trial(rng.sample(tests, j), rng)
    print('15 cap families, augmentation, all rank identities and 1920 orders passed')
