"""Split two disjoint bases B and C using the unknown prefix order on B.

Only greatest (batch maxima), solve (ordinary minimum basis) and select
(cheapest k labels) inspect priorities. The rank-only partition search
is exponential and intended for the comparison model.
"""
from itertools import combinations


def assign(rank, B, C, blocks):
    """Find disjoint B_j with B_j union (C minus C_j) a basis for each j."""
    B, C = set(B), set(C)
    parts = [set(t) for t in blocks]
    r = len(C)
    if B & C or len(B) != r or rank(B) != r or rank(C) != r or rank(B | C) != r:
        raise ValueError("expected disjoint bases")
    if (any(not t for t in parts) or sum(map(len, parts)) != r or
            set().union(*parts) != C):
        raise ValueError("expected a partition of C")

    def search(j, remaining):
        if j == len(parts):
            return []
        t = parts[j]
        for choice in combinations(remaining, len(t)):
            a = set(choice)
            if rank((C-t) | a) == r:
                tail = search(j+1, remaining-a)
                if tail is not None:
                    return [(a, t)] + tail
        return None

    pairs = search(0, B)
    if pairs is None:
        raise AssertionError("no feasible assignment for two bases")
    return pairs


def bad_labels(rank, B, C, pairs, greatest):
    """Test every other-block fundamental support with one maximum per y."""
    queries = {y: {y} for y in B}
    for a, t in pairs:
        base = (C-t) | a
        for y in B-a:
            queries[y].update(b for b in a if rank((base-{b}) | {y}) == len(C))
    maxima = greatest(list(queries.values())) if queries else []
    return {y for y, last in zip(queries, maxima, strict=True) if y != last}


def predict(rank, B, C, blocks, greatest, solve):
    """Return a rank-sized prediction and a set bounding its number of misses."""
    B, C = set(B), set(C)
    pairs = assign(rank, B, C, blocks)
    bad = bad_labels(rank, B, C, pairs, greatest)
    answer = set()
    for a, t in pairs:
        def minor(s, frozen=C-t):
            return rank(frozen | s) - len(frozen)
        answer.update(solve(minor, a | t))
    return answer, bad


def last_groups(rank, B, C, greatest):
    """Group c by the last B label in its fundamental support."""
    support = {c: {b for b in B if rank((B-{b}) | {c}) == len(B)} for c in C}
    maxima = greatest(list(support.values())) if support else []
    groups = {}
    for c, last in zip(support, maxima, strict=True):
        groups.setdefault(last, set()).add(c)
    return list(groups.values())


def score(rank, B, C, blocks, greatest, select):
    """Predict using one selection per block. Return answer, bad labels,
    and the sum of local rank deficits. Misses are at most the sum of
    the last two charges. The answer itself may be dependent.
    """
    B, C = set(B), set(C)
    pairs = assign(rank, B, C, blocks)
    bad = bad_labels(rank, B, C, pairs, greatest)
    answer = set()
    deficit = 0
    for a, t in pairs:
        local = select(a | t, len(t))
        deficit += len(C) - rank((C-t) | local)
        answer.update(local)
    return answer, bad, deficit


def try_uniform(rank, B, C, greatest, select):
    """Exact on success. Return None if the local selection checks fail.

    Success is guaranteed if the contraction by every B prefix restricts
    to a direct sum of uniform matroids on the same partition of C.
    """
    B, C = set(B), set(C)
    parts = last_groups(rank, B, C, greatest)
    answer, bad, deficit = score(rank, B, C, parts, greatest, select)
    return None if bad or deficit else answer


def finest(rank, B, C, least):
    """Find the finest split with at most 2*len(B)-1 sequential minima
    for nonzero rank. These adaptive queries need not cost linear comparisons.
    """
    B, C = set(B), set(C)
    groups = [({c}, set()) for c in C]
    while True:
        for i, (t, owned) in enumerate(groups):
            if len(owned) < len(t):
                break
        else:
            return groups
        fixed = (C-t) | owned
        choices = {x for x in B-owned if rank(fixed | {x}) > len(fixed)}
        x = least(choices)
        for j, (other, keys) in enumerate(groups):
            if x in keys:
                t.update(other)
                owned.update(keys)
                groups.pop(j)
                break
        else:
            owned.add(x)
