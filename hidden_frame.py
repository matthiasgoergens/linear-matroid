"""Recover two-row supports through a hidden quotient. All order access
goes through less. The batched extrema in this prototype use scans."""
from itertools import combinations
from ghost_frame import solve as solve_rows


def least(items, less):
    it = iter(items)
    best = next(it)
    for x in it:
        if less(x, best):
            best = x
    return best


def support(rank, B, x, k, less):
    """For N on B+x, retain k+1 disjoint bases in N* on expensive rows,
    removing earlier bases. Return a smallest feasible named set up to k."""
    E = B | {x}
    r = rank(E)

    def dual(S):
        return len(S) + rank(E - S) - r

    pool = set()
    for _ in range(k+1):
        layer = set()
        while True:
            choices = [b for b in B - pool - layer
                       if dual(layer | {b}) > len(layer)]
            if not choices:
                break
            b = least(choices, lambda i,j: less(j,i))
            if not less(x,b):
                break
            layer.add(b)
        if not layer:
            break
        pool.update(layer)

    for size in range(min(len(pool),k)+1):
        for t in combinations(pool, size):
            left = pool.difference(t)
            if dual(left | {x}) > dual(left):
                return set(t)
    return None


def trim(rows, cap):
    """Find up to cap rows hitting all but two entries in every support."""
    over = next((t for t in rows if len(t) > 2), None)
    if over is None:
        return set()
    if not cap:
        return None
    for b in list(over)[:3]:
        u = trim([t - {b} for t in rows], cap-1)
        if u is not None:
            return u | {b}
    return None


def discover(rank, B, outsiders, d, less):
    A = set()
    k = 2*(d+1)
    while True:
        base = rank(A)
        def minor(s):
            return rank(A | s) - base
        named = {x: support(minor, B, x, k, less) for x in outsiders-A}
        failed = [x for x,t in named.items() if t is None]
        if not failed:
            break
        if len(A) == d:
            return None
        A.add(least(failed, less))
    U = trim(list(named.values()), 2*d*(k+2))
    if U is None:
        return None
    return A, U, {x:t-U for x,t in named.items()}


def solve(rank, B, outsiders, d, less, rng):
    """Return optimum or None. Under the quotient promise always succeeds."""
    B, outsiders = set(B), set(outsiders)
    assert not B & outsiders and rank(B) == rank(B | outsiders) == len(B)
    result = discover(rank, B, outsiders, d, less)
    if result is None:
        return None
    A, U, named = result
    fixed = A | U
    base = rank(fixed)
    chosen = solve_rows(lambda s: rank(s | fixed) - base, B-U, named, less, rng)
    # Free winners lift, even though no member of fixed is certified.
    while len(chosen) < len(B):
        feasible = [x for x in (B | outsiders)-chosen
                    if rank(chosen | {x}) > len(chosen)]
        chosen.add(least(feasible, less))
    return chosen


def drop_rows(rank, B, less):
    """Complement of greedy on B by maximum basis in the dual."""
    removed = set()
    while len(B)-len(removed) > rank(B):
        feasible = [b for b in B-removed if rank(B-removed-{b}) == rank(B)]
        removed.add(least(feasible, lambda i,j: less(j,i)))
    return removed


def via_forests(rank, B, supports, less, rng):
    """Alternative to solve_rows on a dependent spanning set B."""
    from context_frame import solve as forests
    Z = drop_rows(rank, B, less)
    C = B-Z
    def contracted(s):
        return rank(s | Z)-rank(Z)
    proxy = {}
    named = {}
    for x,t in supports.items():
        if t & Z:
            if support(contracted, C, x, 0, less) is not None:
                proxy[x] = set()
            else:
                assert len(t-Z) == 1
                proxy[x] = t-Z
        named[x] = t-Z

    def model(s):
        mapped = set(s) - proxy.keys()
        for x in proxy.keys() & s:
            mapped.update(proxy[x])
        return rank(mapped)

    F = forests(model, C, named, less, rng)
    def reduced(s):
        return model(s | Z) - model(Z)
    chosen = F - drop_rows(reduced, F, less)
    while len(chosen) < rank(B):
        feasible = [x for x in (B | supports.keys())-chosen
                    if rank(chosen | {x}) > len(chosen)]
        chosen.add(least(feasible, less))
    return chosen
