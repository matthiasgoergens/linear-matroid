"""Check the two-sided cut bounds and the stricter observed-row obstruction."""
from functools import lru_cache
from random import Random

from check_free_merge import dim
from check_packet_rows import check, subsets


def best(rank, g, f, allowed, capacity):
    # A state contains the union of used rows and targets (disjoint universes).
    states = {0}
    for v, a in allowed.items():
        choices = {r | t for r in subsets(a) if r.bit_count() <= capacity[v]
                   for t in subsets((f & ~g) & v) if r.bit_count() == t.bit_count()
                   and rank((g ^ r) | t) == rank(g)}
        states = {s | h for s in states for h in choices if not s & h}
    return max(s.bit_count() for s in states) // 2


def joint(order, rank, schedule):
    def audit(g, f, allowed, capacity, proxy):
        rows, targets = g & ~f, f & ~g
        d = rows.bit_count()
        # Compute the exact W by ordered-slice dynamic programming.
        @lru_cache(None)
        def width(v, clip, labels, prefix=0):
            return max((min(clip, rank(prefix | (part & v)) +
                            rank(prefix | (part & ~v)) - rank(prefix)
                            - rank(prefix | part))
                        + width(v, clip, labels, prefix | part)
                        for part in subsets(labels & ~prefix) if part), default=0)
        caps = {}
        for size, cap in schedule:
            for start in range(0, len(order), size):
                v = ((1 << size)-1) << start
                if targets & v and rows & ~v:
                    caps[v] = width(v, cap-1, g | (targets & v))
        for x in subsets(rows):
            for y in subsets(targets):
                deficit = x.bit_count() + y.bit_count() - d
                if deficit <= 0:
                    continue
                value = 0
                for v, cap in caps.items():
                    a = x & ~v
                    value += min(cap, rank((g ^ a) | (y & v)) - rank(g ^ a))
                assert value >= deficit
        size = best(rank, g, f, {v: rows & ~v for v in caps}, caps)
        assert 3 * size >= d
        scores.append((size, d))
    scores = []
    check(order, rank, schedule, audit)
    return scores


def example():
    # a, b independent. y = a+b and z = b. Other labels are loops.
    cols = [0, 3, 2, 0, 1, 2, 0, 0]
    def rank(s):
        return dim(c for i, c in enumerate(cols) if s >> i & 1)
    def witness(g, f, allowed, capacity, proxy):
        assert (g, f) == (48, 6)
        assert proxy[:3] == (1, 2, 4)
        assert allowed == {3: 48, 15: 16} and capacity == {3: 1, 15: 1}
        assert best(rank, g, f, allowed, capacity) == 1
        assert best(rank, g, f, {3: 48, 15: 48}, capacity) == 2
        print('Nested example: observed 1, unrestricted 2')
    assert check([1, 16, 32, 2, 4, 8, 64, 128], rank, [(2, 2), (4, 4)], witness)[0]


if __name__ == '__main__':
    example()
    rng = Random(211)
    results = []
    for _ in range(3000):
        cols = [rng.randrange(16) for _ in range(8)]
        rank = lru_cache(None)(lambda s: dim(c for i, c in enumerate(cols) if s >> i & 1))
        order = [1 << i for i in range(8)]
        rng.shuffle(order)
        results.extend(joint(order, rank, [(2, 2), (4, 4)]))
    print('Nontrivial inputs and full assignments:', len(results),
          sum(m == d for m, d in results))
