"""Largest safe nested quotas for fixed, ordered, disjoint batches.
All work here is weight independent. Batches start at layer one.
"""
from heapq import heappop, heappush


def largest(batches, circuits):
    batches = list(map(frozenset, batches))
    layer = {x: j for j, group in enumerate(batches, 1) for x in group}
    if len(layer) != sum(map(len, batches)):
        raise ValueError("overlapping layers")
    arcs = [{} for _ in range(len(batches)+1)]
    for j, group in enumerate(batches, 1):
        arcs[j-1][j] = len(group)
        arcs[j][j-1] = 0
    for c in circuits:
        levels = sorted(layer[x] for x in c)
        j = levels[-1]
        # Between consecutive occupied layers the strongest bound
        # comes from the smallest source index.
        i = 0
        for k, level in enumerate(levels):
            if level > i:
                cost = len(levels)-k-1
                arcs[i][j] = min(cost, arcs[i].get(j, cost))
            i = level
    q = [0]+[len(layer)+1]*len(batches)
    heap = [(0, 0)]
    while heap:
        d, i = heappop(heap)
        if d != q[i]:
            continue
        for j, cost in arcs[i].items():
            if d+cost < q[j]:
                q[j] = d+cost
                heappush(heap, (q[j], j))
    return q
