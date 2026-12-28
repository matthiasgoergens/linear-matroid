"""Pool multiple projections. Sort and extrema oracles alone inspect priorities."""
from math import isqrt

from table_route import projected_union


def pooled(rank, ground, frozen, pool, levels, order, greatest, rng):
    """Each query contracts C in frozen. Pool is always available.
    An occurrence in C is a loop for that query. All keys are shared.
    """
    def scan(c, seq):
        ans = set()
        for x in seq:
            if rank(c | ans | {x}) > rank(c | ans):
                ans.add(x)
        return ans

    def recurse(domain, depth):
        if depth == 0:
            seq = order(domain)
            return [scan(c, seq) for c in frozen]
        sample = pool | {x for x in domain - pool if rng.randrange(2)}
        bases = recurse(sample, depth-1)
        keep = set(pool)
        queries = {}
        for x in domain - pool:
            support = set()
            for c, f in zip(frozen, bases, strict=True):
                if x in f or rank(c | f | {x}) > rank(c | f):
                    keep.add(x)
                    break
                support.update(y for y in f if
                               rank(c | (f-{y}) | {x}) == rank(c | f))
            else:
                if support:
                    queries[x] = support | {x}
        for x, last in zip(queries, greatest(list(queries.values())), strict=True):
            if last != x:
                keep.add(x)
        # Reuse the order of the pool via a merge when charging comparisons.
        # The supplied oracle can also simply re-sort for tests.
        seq = order(keep)
        return [scan(c, seq) for c in frozen]

    return recurse(ground, levels)


def partition(rank, ground, basis, order, least, greatest, rng, scale=None, cap=None):
    """Return (certified winners, release blocks, exact answers or None).
    An optional cap stops after training when the pool exceeds it.
    """
    n = len(ground)
    length = max(2, n.bit_length()) if scale is None else scale
    levels = (length-1).bit_length()
    d = length*levels
    count = d * (isqrt(d-1)+1)
    train = {x for x in basis if rng.randrange(d) == 0}
    fixed = basis-train
    f, = pooled(rank, ground, [fixed], set(), levels, order, greatest, rng)

    def residual(a):
        return rank(f | a) - len(f)

    pool = f | projected_union(residual, fixed, ground-f, least, greatest, rng)
    blocks = [set() for _ in range(count)]
    for x in basis:
        blocks[rng.randrange(count)].add(x)
    if cap is not None and len(pool) > cap:
        return pool, blocks, None

    # The first sort is charged once. Merging each additional sorted list
    # by inserting into the pool via binary search costs O(log n) per key.
    base = order(pool)
    def reuse(items):
        extra = order(items-pool)
        # Ask for the relative order only through the supplied oracle.
        # Pair sorts implement binary search in a gap of the original pool.
        gaps = {}
        for x in extra:
            lo, hi = 0, len(base)
            while lo < hi:
                mid = (lo+hi)//2
                if order([x, base[mid]])[0] == x:
                    hi = mid
                else:
                    lo = mid+1
            gaps.setdefault(lo, []).append(x)
        out = []
        for i, y in enumerate(base):
            out.extend(gaps.get(i, []))
            out.append(y)
        out.extend(gaps.get(len(base), []))
        return out

    return pool, blocks, pooled(rank, ground, [basis-t for t in blocks], pool,
                                levels, reuse, greatest, rng)
