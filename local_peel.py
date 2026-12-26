"""Produce a certified list for every interval from a partial order.

Positions are 0,...,n-1. pred[x] is the bit mask of labels known
cheaper than x (transitively closed). The unweighted work is expensive.
"""
from functools import cmp_to_key
from heapq import merge


def sweep(pred, less, d):
    if d < 1:
        raise ValueError
    n = len(pred)
    stamp = [0] * n
    rank = list(range(n))
    calls = 0
    events = []

    def compare(a, b):
        nonlocal calls
        if a == b:
            return 0
        calls += 1
        return -1 if less(a, b) else 1

    key = cmp_to_key(compare)
    topo = sorted(range(n), key=lambda x: pred[x].bit_count())
    for s in range(n, 0, -1):
        for l in range(n-s+1):
            while True:
                paths = {}
                for x in topo:
                    if stamp[x] or not l <= x < l+s:
                        continue
                    best = max((p for y, p in paths.items() if pred[x] >> y & 1),
                               key=len, default=[])
                    paths[x] = best + [x]
                path = max(paths.values(), key=len, default=[])
                if d * len(path) < s:
                    break
                old = [sorted((x for x in range(max(0, i), min(n, i+s))
                               if stamp[x]), key=rank.__getitem__)
                       for i in (l-s, l, l+s)]
                # Recompute a global linear extension after each local merge.
                # Its restrictions to the old chunks need no weight queries.
                joined = list(merge(path, *old, key=key))
                events.append((l, s, path))
                for x in path:
                    stamp[x] = s
                for a, b in zip(joined, joined[1:]):
                    if pred[b] >> a & 1:
                        continue
                    extra = pred[a] | (1 << a)
                    for y in range(n):
                        if y == b or pred[y] >> b & 1:
                            pred[y] |= extra
                rank = [p.bit_count() for p in pred]
                topo = sorted(range(n), key=rank.__getitem__)
    return stamp, rank, events, calls


def local_chain(stamp, rank, l, s):
    return sorted((x for x in range(l, l+s) if stamp[x] >= s),
                  key=rank.__getitem__)
