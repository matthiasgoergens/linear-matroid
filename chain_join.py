"""Deterministic chain certificate. Only less() reads weights.

Layout order is 0,...,n-1. Result is (one sorted list, predecessor masks,
number of calls). Computation on the transitive closure is deliberately
expensive. See CHAIN_JOIN.md for the parameter choices.
"""
from heapq import merge
from functools import cmp_to_key


def prepare(n, less, cutoff=8, root_parts=16):
    if n < 0 or cutoff < 1 or root_parts < 1:
        raise ValueError
    pred = [0] * n
    count = 0

    def compare(x, y):
        nonlocal count
        if x == y:
            return 0
        count += 1
        return -1 if less(x, y) else 1

    key = cmp_to_key(compare)

    def certify(order):
        # The observed comparisons imply every relation in a sorted output.
        # Insert adjacent relations, preserving closure even through vertices
        # no longer taking part in this merge.
        for a, b in zip(order, order[1:]):
            if pred[b] >> a & 1:
                continue
            extra = pred[a] | (1 << a)
            for x in range(n):
                if x == b or pred[x] >> b & 1:
                    pred[x] |= extra
        return order

    def peel(lo, hi, limit):
        pool = set(range(lo, hi))
        while len(pool) >= limit:
            paths = {}
            for x in sorted(pool, key=lambda v: pred[v].bit_count()):
                head = max((p for y, p in paths.items() if pred[x] >> y & 1),
                           default=[], key=len)
                paths[x] = head + [x]
            path = max(paths.values(), key=len)
            if len(path) < limit:
                break
            pool.difference_update(path)
            yield path

    def visit(lo, h):
        hi = min(n, lo + (1 << h))
        if lo >= hi:
            return
        if h <= cutoff:
            certify(sorted(range(lo, hi), key=key))
            return
        mid = lo + (1 << (h - 1))
        visit(lo, h-1)
        visit(mid, h-1)
        t = h*h
        limit = ((1 << h) + t - 1) // t
        strips = []
        for a, b in ((lo, min(mid, n)), (mid, hi)):
            for path in peel(a, b, limit):
                ends = []
                for i in range(0, len(path), t):
                    ends.append(path[i])
                    if i+1 < len(path):
                        ends.append(path[min(i+t, len(path))-1])
                strips.append(ends)
        certify(list(merge(*strips, key=key)))

    visit(0, max(0, (n-1).bit_length()))
    limit = max(1, (n + root_parts - 1) // root_parts)
    chain = certify(list(merge(*peel(0, n, limit), key=key)))
    return chain, pred, count
