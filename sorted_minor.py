"""Comparison-model reduction for a matroid with one sorted subset.

Basis enumeration can be exponential. Only before, the ordinary minor
solver, and the two batch extrema oracles inspect the hidden priorities.
"""
from itertools import combinations

from key_repair import square


def _scan(rank, seq, fixed=()):
    out = set()
    fixed = set(fixed)
    start = rank(fixed)
    for x in seq:
        if rank(fixed | out | {x}) > start + len(out):
            out.add(x)
    return out


def _contract(rank, fixed):
    base = rank(fixed)
    return lambda a: rank(fixed | a) - base


def _compress(rank, outside, chain):
    """Settle chain items whose decisions agree at both extreme interleavings."""
    early = _scan(rank, chain)
    late = _scan(rank, chain, outside)
    assert late <= early and len(early-late) <= len(outside)
    return late, [x for x in chain if x in early-late]


def _forecast(rank, outside, chain, before, probes):
    """Return an optimum of a completion and its unresolved outside targets."""
    domain = outside | set(chain)
    r = rank(domain)
    bases = [b for t in combinations(domain, r) if rank(b := frozenset(t)) == r]
    copies = [1]*len(bases)
    gaps = [[] for _ in range(len(chain)+1)]
    unresolved = []
    for x in outside:
        forecasts = {}
        for i, basis in enumerate(bases):
            indices = range(len(chain)) if x in basis else reversed(range(len(chain)))
            for j in indices:
                y = chain[j]
                if (x in basis) != (y in basis) and rank(basis ^ {x, y}) == r:
                    forecasts[i] = j
                    break
        # All gaps from lo through hi inclusive agree with this row's probes.
        lo, hi = 0, len(chain)
        for _ in range(probes):
            if not forecasts:
                break
            half = sum(copies[i] for i in forecasts)//2
            for i in sorted(forecasts, key=forecasts.get):
                half -= copies[i]
                if half < 0:
                    mid = forecasts[i]
                    break
            if before(chain[mid], x):
                lo = mid+1
            else:
                hi = mid
            forecasts = {i: j for i, j in forecasts.items() if lo <= j < hi}
        for i in forecasts:
            copies[i] += copies[i] << probes
        unresolved.append((x, forecasts.keys()))
        gaps[lo].append(x)

    completion = []
    for gap, x in zip(gaps, chain):
        completion.extend(gap)
        completion.append(x)
    completion.extend(gaps[-1])
    optimum = _scan(rank, completion)
    b = bases.index(optimum)
    return optimum, {x for x, targets in unresolved if b in targets}


def solve_sorted(rank, domain, chain, solve, before, least, greatest, rng,
                 D=2, probes=None):
    """Find a minimum basis, given chain in increasing priority order.

    solve(rank, domain) returns a minimum basis on an ordinary minor.
    The default probe cap buys expected total oracle volume at most
    (1+1/D) times the number of labels outside the chain. Lower probe
    caps trade this volume guarantee for fewer probes.
    """
    if D < 1 or (probes is not None and probes < 0):
        raise ValueError("D must be positive and probes nonnegative")
    if probes is None:
        probes = 512*D*D
    chain = list(chain)
    domain = set(domain)
    if len(set(chain)) != len(chain) or not set(chain) <= domain:
        raise ValueError("chain must list distinct labels from domain")
    outside = domain-set(chain)
    fixed, chain = _compress(rank, outside, chain)
    residual = _contract(rank, fixed)
    if not chain:
        return fixed | (solve(residual, outside) if outside else set())

    forecast, _ = _forecast(residual, outside, chain, before, probes)
    forced = forecast & set(chain)
    pred = forced | solve(_contract(residual, forced), outside)

    # Use integer occurrence IDs so the square never uses public ID
    # comparisons on opaque labels, even within singleton keys.
    keys = chain + list(outside)
    def labels(indices):
        return {keys[i] for i in indices}

    def child(frozen, rows, rest):
        live = rows | rest
        if not live:
            return set()
        winners = solve(_contract(residual, labels(frozen)), labels(live))
        return {i for i in live if keys[i] in winners}

    rows = {i for i, key in enumerate(keys) if key in pred}
    rest = set(range(len(keys)))-rows
    s = {i for i in rows if not rng.randrange(8*D)}
    t = {keys[i] for i in rest if not rng.randrange(8*D)}
    answer = square(lambda a: residual(labels(a)), set(), rows, rest, s, t,
                    keys.__getitem__, least, greatest, child)
    return fixed | labels(answer)
