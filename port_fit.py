"""Fit a path relaxation to a reference basis. See PORT_FIT.md.

Only rank queries, set operations and public tie breaks. No price comparisons.
The caller removes loops and supplies a partition into ordered buckets.
"""


def fit(rank, basis, buckets):
    B = set(basis)
    order = [x for group in buckets for flag in (False, True)
             for x in group if (x in B) == flag]
    E = set(order)
    assert len(order) == len(E) and B <= E and rank(E) == rank(B) == len(B)
    assert all(rank({x}) == 1 for x in E)
    X = E-B
    rows, outside = [], []
    prefixes = [set()]
    d = 0
    for x in order:
        if x in B:
            rows.append(x)
            prefixes.append(prefixes[-1] | {x})
        else:
            outside.append(x)
            prefixes[-1].add(x)
            d = max(d, rank(prefixes[-1])-len(rows))
    first = next(i for i,p in enumerate(prefixes) if len(p)-i >= d)
    chosen = set(outside[:d])
    layout = []
    later = E
    for i in range(len(B), first-1, -1):
        q = prefixes[i].copy()
        height = min(i+d, rank(q | X))
        if height == rank(q | X):
            q |= X
        for x in sorted((later & X)-q):
            if rank(q) == height:
                break
            if rank(q | {x}) > rank(q):
                q.add(x)
        assert q <= later and rank(q) == height, (order,rows, prefixes,i,d,q,later,rank(q),height)
        if i < len(B):
            layout = sorted(later-q-{rows[i]}) + [rows[i]] + layout
        if i == first:
            layout = rows[:first] + sorted(q-B-chosen) + outside[:d] + layout

        later = q
    return d, layout
