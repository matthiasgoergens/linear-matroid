"""Random pivot buffers for minimum basis. Structural rank queries are free."""
from random import Random


def lazy_basis(labels, rank, less, rng):
    """rank takes a frozenset. less is a strict order. Return basis and calls."""
    chosen = set()
    calls = 0
    stack = [(frozenset(), tuple(labels))]
    while stack:
        before, buf = stack.pop()
        # Restrict to buf after contracting before. Loop and coloop tests
        # use only sets, so we can do them before another partition.
        end = before.union(buf)
        a, b = rank(before), rank(end)
        active = []
        forced = set()
        for x in buf:
            if rank(before | {x}) == a:
                continue
            if rank(end - {x}) < b:
                forced.add(x)
            else:
                active.append(x)
        chosen.update(forced)
        if not active:
            continue
        before = before.union(forced)
        pivot = active.pop(rng.randrange(len(active)))
        lo, hi = [], []
        for x in active:
            (lo if less(x, pivot) else hi).append(x)
        calls += len(active)
        prefix = before.union(lo)
        if rank(prefix | {pivot}) > rank(prefix):
            chosen.add(pivot)
        if hi:
            stack.append((prefix | {pivot}, hi))
        if lo:
            stack.append((before, lo))
    return chosen, calls


def check():
    from functools import lru_cache
    from fractions import Fraction

    rng = Random(451)
    for n in range(1, 9):
        labels = tuple(range(n))
        for _ in range(20):
            cols = [rng.randrange(1 << rng.randrange(1, n+1)) for _ in labels]

            @lru_cache(None)
            def rank(s):
                pivots = {}
                for i in s:
                    x = cols[i]
                    while x:
                        j = x.bit_length()
                        if j not in pivots:
                            pivots[j] = x
                            break
                        x ^= pivots[j]
                return len(pivots)

            for _ in range(30):
                order = rng.sample(labels, n)
                w = {x: i for i, x in enumerate(order)}
                ref = frozenset()
                for x in order:
                    if rank(ref | {x}) > len(ref):
                        ref |= {x}
                ans, _ = lazy_basis(labels, rank, lambda x, y: w[x] < w[y], rng)
                assert ans == ref

            # Average over all input orders and all pivot ranks exactly.
            # Given a split, either child has a fresh uniform order.
            @lru_cache(None)
            def expected(pre, buf):
                end = pre | buf
                forced = frozenset(x for x in buf if rank(end-{x}) < rank(end))
                live = buf - forced - {x for x in buf if rank(pre|{x}) == rank(pre)}
                if not live:
                    return Fraction()
                pre |= forced
                m = len(live)
                cost = Fraction(m-1)
                from itertools import combinations
                from math import comb
                for x in live:
                    for j in range(m):
                        for sub in combinations(live-{x}, j):
                            lo = frozenset(sub)
                            hi = live-lo-{x}
                            cost += (expected(pre, lo) + expected(pre|lo|{x}, hi)) / (
                                m*m*comb(m-1, j))
                assert cost <= 4*m
                return cost

            expected(frozenset(), frozenset(labels))
    print('160 binary representations, 4800 direct checks and exact mean recurrences')


if __name__ == '__main__':
    check()
