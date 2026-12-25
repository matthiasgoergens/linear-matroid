"""Exhaustive comparison-tree compiler for small matroids, with opaque weights."""
from functools import lru_cache
from math import comb
from itertools import permutations
from collections import defaultdict


def lengths(n, rank, compact=False):
    """Optimise over all trees. Default to the Lean packets, optionally use subset indices."""
    full = (1 << n) - 1
    ranks = [rank({x for x in range(n) if s >> x & 1}) for s in range(1 << n)]

    @lru_cache(None)
    def total(p, remaining):
        if not remaining:
            return ranks[p]
        bit = remaining & -remaining
        return total(p, remaining-bit) + total(p | bit, remaining-bit)

    @lru_cache(None)
    def charge(p, ground, left):
        m = ground.bit_count()
        tail = ground
        seen = p
        errors = 0
        while tail:
            bit = tail & -tail
            tail -= bit
            delta = total(seen | bit, tail) - total(seen, tail)
            forecast = 2*delta <= 1 << tail.bit_count()
            errors += forecast != bool(left & bit)
            seen |= left & bit
        scaled = ((m - left.bit_count() + 2*ranks[p | left]) << m) - 2*total(p, ground)
        assert errors << m <= 2*scaled
        # Common units 2^(m+1). Check both directional bills and h.
        right = ground-left
        def loss(base, s):
            k = s.bit_count()
            exp_rank = (total(base, s)-(ranks[base] << k)) << (m+1-k)
            return (k << m)-exp_rank, ((ranks[base|s]-ranks[base]) << (m+1))-exp_rank
        u, v = loss(p, ground)
        a, b = loss(p, left)
        c, d = loss(p|left, right)
        gap = b+c-scaled
        assert gap >= 0 and u+v+2*gap == a+b+c+d
        if compact:
            return 1 + m.bit_length() + (comb(m, errors)-1).bit_length()
        return 2 + (m.bit_length()+1)*errors

    @lru_cache(None)
    def solve(p, ground, order):
        if len(order) < 2:
            return 1
        best = None
        left = 0
        for i in range(1, len(order)):
            left |= 1 << order[i-1]
            cost = (charge(p, ground, left) + solve(p, left, order[:i])
                    + solve(p | left, ground-left, order[i:]))
            best = cost if best is None else min(best, cost)
        return best

    return {order: solve(0, full, order) for order in permutations(range(n))}


def compile_tree(n, rank, compact=False):
    """Mass of each insertion slot conditional on the existing sorted prefix."""
    code = lengths(n, rank, compact)
    scale = max(code.values())
    table = defaultdict(lambda: [0]*n)
    for order, length in code.items():
        known = ()
        weight = 1 << (scale-length)
        for x in range(n):
            slot = sum(y < x for y in order[:order.index(x)])
            table[known][slot] += weight
            known = known[:slot] + (x,) + known[slot:]
    assert sum(table[()]) <= 1 << scale

    def run(less):
        known = ()
        for x in range(n):
            weights = table[known]
            lo, hi = 0, x
            while lo < hi:
                middle = (sum(weights[lo:hi+1])+1)//2
                j = lo
                while weights[j] < middle:
                    middle -= weights[j]
                    j += 1
                if j > lo and less(x, known[j-1]):
                    hi = j-1
                elif j < hi and less(known[j], x):
                    lo = j+1
                else:
                    lo = hi = j
            known = known[:lo] + (x,) + known[lo:]
        return known
    return run, code
