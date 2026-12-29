"""Check all labelled matroids of size at most four and rank at most half."""
from itertools import combinations, permutations


def matroids(n, d):
    candidates = list(combinations(range(n), d))
    for mask in range(1, 1 << len(candidates)):
        bases = [sum(1 << i for i in b) for j, b in enumerate(candidates)
                 if mask >> j & 1]
        r = [max((s & b).bit_count() for b in bases) for s in range(1 << n)]
        if all(r[x] + r[y] >= r[x | y] + r[x & y]
               for x in range(1 << n) for y in range(1 << n)):
            yield r


def greedy(rank, order):
    chosen = seen = 0
    for i in order:
        new = seen | (1 << i)
        if rank(new) > rank(seen):
            chosen |= 1 << i
        seen = new
    return chosen


def check(n, d, r):
    k = n - d
    cap = n + k
    full = (1 << n) - 1
    end = (1 << k) - 1
    universe = (1 << (2 * cap)) - 1

    def rank(s):
        x = (s >> k) & full
        y = (s >> (k + n)) & full
        c = (s >> (k + 2 * n)).bit_count()
        dual = x.bit_count() - d + r[full ^ x]
        middle = min(dual + y.bit_count(), k + r[y])
        return min(cap, s.bit_count(), middle + k + c)

    ranks = list(map(rank, range(universe + 1)))
    for s, a in enumerate(ranks):
        m = min(s.bit_count(), 2 * cap - s.bit_count())
        cut = a + ranks[s ^ universe] - cap
        assert max(min(k, m), m - d) <= cut <= m
        assert n * cut >= k * m
    half = greedy(rank, range(k + 2 * n))
    assert ranks[half] == ranks[universe ^ half] == cap
    for order in permutations(range(n)):
        want = greedy(r.__getitem__, order)
        labels = [*range(k), *(k + i for i in reversed(order)),
                  *(k + n + i for i in order), *range(k + 2 * n, 2 * cap)]
        assert greedy(rank, labels) == end | ((full ^ want) << k) | (want << (k + n))
    return universe + 1


if __name__ == '__main__':
    counts = [check(n, d, r) for n in range(1, 5) for d in range(n // 2 + 1)
              for r in matroids(n, d)]
    print(len(counts), 'matroids,', sum(counts), 'oriented cuts')
