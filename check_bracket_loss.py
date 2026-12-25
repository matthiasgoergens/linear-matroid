"""Exhaust all disjoint failed subfamilies, separators and candidate
linkages in small bracket systems. The natural ID order is the true one.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random


def subsets(s):
    for j in range(len(s) + 1):
        for t in combinations(s, j):
            yield frozenset(t)


def check(columns, brackets, counts, uniform=None):
    ground = frozenset(range(len(columns)))

    @lru_cache(None)
    def rank(s):
        if uniform is not None:
            return min(uniform, sum(columns[i] != 0 for i in s))
        rows = {}
        for j in s:
            v = columns[j]
            while v:
                if v.bit_length() not in rows:
                    rows[v.bit_length()] = v
                    break
                v ^= rows[v.bit_length()]
        return len(rows)

    def free(i, s):
        return rank(s | {i}) > rank(s)

    def left(i):
        return (brackets[i][0], 1, i) if i in brackets else (i, 0, i)

    def right(i):
        return (brackets[i][1], -1, i) if i in brackets else (i, 0, i)

    lists = {}
    below = set()
    for i, (a, b) in brackets.items():
        assert a < i < b and a not in brackets and b not in brackets
        others = ground - {i}
        early = frozenset(y for y in others if right(y) < left(i))
        late = frozenset(y for y in others if left(y) < right(i))
        p = frozenset(y for y in others if y <= a)
        q = frozenset(y for y in others if y < b)
        assert early <= p <= q <= late
        if free(i, early) and not free(i, late):
            if not free(i, p):
                lists[i] = p - early
                below.add(i)
            elif free(i, q):
                lists[i] = late - q

    for x in subsets(lists):
        if not x or any(max(brackets[i][0], brackets[j][0]) <
                        min(brackets[i][1], brackets[j][1])
                        for i, j in combinations(x, 2)):
            continue
        counts[len(x)] += 1
        if x & below and x - below:
            counts['mixed'] += 1
        for w in subsets(ground - x):
            # Strongest J for this W includes every covered list.
            assert sum(lists[i] <= w for i in x) <= rank(w) + rank(ground-w) - rank(ground)
        # Search for the actual paired shores and contractions, independent
        # of any proof by uncrossing. Delete all other labels.
        for assignment in product(*(lists[i] for i in x)):
            y = frozenset(assignment)
            if len(y) != len(x):
                continue
            assert not x & y
            if any(rank(c | x) == rank(c | y) == rank(c | x | y) == rank(c) + len(x)
                   for c in subsets(ground - x - y)):
                break
        else:
            raise AssertionError((columns, brackets, x, lists))


if __name__ == '__main__':
    rng = Random(1009)
    results = Counter()
    for _ in range(5000):
        n = rng.randrange(5, 11)
        dim = rng.randrange(1, n)
        points = [-1] + [i for i in range(n) if rng.random() < 0.35] + [n]
        slots = {i: (rng.choice([j for j in points if j < i]),
                     rng.choice([j for j in points if j > i]))
                 for i in range(n) if i not in points}
        check([rng.randrange(1 << dim) for _ in range(n)], slots, results)
    # Parallel pairs, alternating the side of the wide item's true position.
    check([1, 4, 1, 8, 2, 16, 2], {0: (-1, 7), 2: (1, 3), 4: (3, 5), 6: (-1, 7)}, results)
    # Rank-four uniform with loop separators. All four narrow losers fail.
    check([1]*4 + [0, 1]*4, {**{x: (-1, 12) for x in range(4)},
                             **{x: (x-1, x+1) for x in (5, 7, 9, 11)}},
          results, uniform=4)
    assert results['mixed'] and results[4]
    print(results)
