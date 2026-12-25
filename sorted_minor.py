"""Comparison-model reduction for a matroid with one sorted subset.

Basis enumeration can be exponential. Only before and the ordinary minor
solver inspect the hidden priorities.
"""
from itertools import combinations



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
    """Return the two extremal answers and unresolved late-basis forecasts."""
    domain = outside | set(chain)
    r = rank(domain)
    bases = [b for t in combinations(domain, r) if rank(b := frozenset(t)) == r]
    copies = [1]*len(bases)
    gaps = [[[] for _ in range(len(chain)+1)] for _ in range(2)]
    unresolved = []
    for x in outside:
        forecasts = {}
        for i, basis in enumerate(bases):
            if x in basis:
                continue
            for j in reversed(range(len(chain))):
                y = chain[j]
                if y in basis and rank(basis ^ {x, y}) == r:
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
        gaps[0][lo].append(x)
        gaps[1][hi].append(x)

    def complete(slots):
        seq = []
        for gap, x in zip(slots, chain):
            seq.extend(gap)
            seq.append(x)
        seq.extend(slots[-1])
        return _scan(rank, seq)

    early, late = map(complete, gaps)
    b = bases.index(late)
    return early, late, {x for x, targets in unresolved if b in targets}


def solve_sorted(rank, domain, chain, solve, before, D=2, probes=None):
    """Minimum basis with a known increasing chain and one ordinary solve.

    With 3D probes per unsorted label, at most (1+1/D) times the
    number of unsorted labels go to the oracle. Smaller caps are
    allowed for testing and change only the size guarantee.
    """
    if D < 1 or (probes is not None and probes < 0):
        raise ValueError("D must be positive and probes nonnegative")
    if probes is None:
        probes = 3*D
    chain = list(chain)
    domain = set(domain)
    if len(set(chain)) != len(chain) or not set(chain) <= domain:
        raise ValueError("chain must list distinct labels from domain")
    outside = domain-set(chain)
    fixed, chain = _compress(rank, outside, chain)
    if chain:
        early, late, marks = _forecast(_contract(rank, fixed), outside,
                                       chain, before, probes)
        fixed.update(early.intersection(chain))
        uncertain = (late-early).intersection(chain)
        assert len(uncertain) <= len(marks)
        assert probes*len(marks) <= 2*len(outside)+len(chain)
        outside.update(uncertain)
    return fixed | (solve(_contract(rank, fixed), outside) if outside else set())
