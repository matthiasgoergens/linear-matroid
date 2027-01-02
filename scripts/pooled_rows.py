"""Peel single occurrences, then use the transposed forest algorithm.
Each group shares a grounding date. The plan needs no price comparisons.
"""
from transpose_forest import solve


def plan(groups, supports):
    live = set(supports)
    pivots = {}
    high = set()
    cells = [set(g) for g in groups]
    while True:
        rows = set().union(*cells)
        occ = {b: {x for x in live if b in supports[x]} for b in rows}
        hit = next(((g, b) for g in cells if len(g) > 1 for b in g
                    if len(occ[b]) == 1), None)
        if hit is None:
            break
        g, b = hit
        x, = occ[b]
        assert len(g & supports[x]) >= 2
        pivots[b] = x
        live.remove(x)
        g.remove(b)
    for g in cells:
        if len(g) > 1:
            assert all(len(occ[b]) >= 2 for b in g)
        for b in g:
            if sum(len(supports[x]) > 1 for x in occ[b]) > 2:
                high.add(b)
    donors = {b: next(iter(g & rows)) for g in groups for b in g - rows}
    return pivots, donors, high


def predict(rank, groups, supports, earlier, less, rng):
    pivots, donors, high = plan(groups, supports)
    selected = set(pivots.values())
    frozen = selected | high
    assert rank(frozen) == len(frozen)
    rows = set().union(*groups) - pivots.keys() - high
    def minor(a):
        return rank(a | frozen) - len(frozen)
    residual = {x: t & rows for x, t in supports.items() if x not in selected}
    residual.update({x: {b} & rows for x, b in donors.items()})
    for x, t in residual.items():
        p = earlier[x]
        assert minor(p | t | {x}) == minor(p | t)
        for b in list(t):
            u = p | (t - {b})
            if minor(u | {x}) == minor(u):
                t.remove(b)
    return selected | solve(minor, rows, residual, less, rng), pivots, high
