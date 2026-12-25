"""Repeated dates, then selection. Only batch oracles, less and select
inspect weights. The graphic prototype scans paths directly."""
from context_frame import forest
from parallel_tree import prepare


def predict(rank, basis, outside, least, greatest, less, select, rng):
    A, B = set(basis), set(outside)
    tree = prepare(rank, A, B, least, greatest, rng)
    # None as a date denotes an edge before every real edge.
    edges = {i:(b, c) for i,(b,c,_) in enumerate(tree)}
    dates = [a for b,c,a in tree]
    for b in B:
        edges[len(dates)] = (b,None)
        dates.append(b)

    def before(i,j):
        x, y = dates[i], dates[j]
        if x == y:
            return i < j
        return x is None or (y is not None and less(x,y))

    accepted = forest(edges, before, rng)
    bad = {x for i,x in enumerate(dates) if i not in accepted}
    assert None not in bad
    chosen = set(select((A | B) - bad, len(A)))
    return chosen, bad, len(A)-rank(chosen)
