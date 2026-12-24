"""Local median pivots on an arbitrary rank oracle. Comparisons only."""
from functools import cmp_to_key
from local_pivots import split_at


def local_basis(rank, blocks, less):
    """Minimum basis, per-block and residual comparisons, and live widths.

    rank takes a frozenset of original labels. blocks partitions the ground.
    less implements a strict order (including any tie-breaking).
    """
    blocks = [frozenset(block) for block in blocks]
    ground = frozenset().union(*blocks)
    if len(ground) != sum(map(len, blocks)):
        raise ValueError('blocks must be disjoint')
    calls = 0

    def compare(x, y):
        nonlocal calls
        if x == y:
            return 0
        calls += 1
        return -1 if less(x, y) else 1

    key = cmp_to_key(compare)

    def solve(pre, buf):
        end = pre.union(buf)
        r, s = rank(pre), rank(end)
        if r == s:
            return frozenset()
        if s - r == len(buf):
            return frozenset(buf)
        # Uniform rank-one and corank-one active minors need only one scan.
        active = []
        forced = set()
        for x in buf:
            if rank(pre | {x}) == r:
                continue
            if rank(end - {x}) < s:
                forced.add(x)
            else:
                active.append(x)
        if not active:
            return frozenset(forced)
        pre = pre.union(forced)
        k = s - rank(pre)
        if k == 1:
            forced.add(min(active, key=key))
        elif k == len(active)-1:
            forced.update(set(active) - {max(active, key=key)})
        else:
            left, right = split_at(active, len(active)//2, key)
            forced.update(solve(pre, left))
            forced.update(solve(pre.union(left), right))
        return frozenset(forced)

    committed, live = set(), set()
    counts, widths = [], []
    for block in blocks:
        before = calls
        outside = ground - block
        lower = solve(outside, block)
        upper = solve(frozenset(), block)
        assert lower <= upper
        committed.update(lower)
        live.update(upper - lower)
        counts.append(calls-before)
        widths.append(len(upper)-len(lower))
    before = calls
    committed.update(solve(frozenset(committed), live))
    return committed, counts, calls-before, widths
