"""Compress greedy winners using two graphic forests. Order access is via less.
The forest prototype uses direct path scans instead of shared maxima.
"""
from itertools import combinations
from context_frame import adjacency, forest, path


def compress(rank, rows, earlier, less, rng, trace=None):
    """earlier[x] is any known set of strict predecessors of x.
    Return None if two endpoints do not suffice. Otherwise return a
    superset of the greedy basis, of cardinality at most len(rows).
    The rows are ground labels and can be dependent.
    """
    rows = set(rows)
    root = object()
    edges, deps = {}, {}
    for x, given in earlier.items():
        D = set(given)
        assert x not in D and D <= earlier.keys()
        if x in rows:
            # Use the trivial one-endpoint explanation even for loops.
            D = set()
        deps[x] = D
        if rank(D | {x}) == rank(D):
            continue
        if x in rows:
            edges[x] = (x, root)
            continue
        ends = next((t for k in (1, 2) for t in combinations(rows, k)
                     if rank(D | set(t) | {x}) == rank(D | set(t))), None)
        if ends is None:
            return None
        edges[x] = ends if len(ends) == 2 else (ends[0], root)

    F = forest(edges, less, rng)
    adj = adjacency(edges, F)
    updated = {x: edges[x] for x in F}
    for x in edges.keys() - F:
        a, b = edges[x]
        vertices, labels = path(adj, a, b)
        if root in vertices:
            continue
        U = labels | deps[x]
        for y in labels:
            U.update(deps[y])
        if rank(U | {x}) > rank(U):
            updated[x] = (a, root)
    if trace is not None:
        trace.update(original=edges, first=F, second=updated)
    return forest(updated, less, rng)
