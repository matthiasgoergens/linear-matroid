"""A graphic filter from an unordered basis. Integer IDs. Batch extrema
and the forest's path maxima use direct scans in this prototype.
"""
from collections import defaultdict
from table_route import build
from context_frame import forest


def prepare(rank, basis, outside, least, greatest, rng):
    """Return edges (u,v,date). None is the root, absent date means
    initially parallel. Only basis keys are compared.
    """
    A, B = set(basis), set(outside)
    r = len(A)
    assert A.isdisjoint(B) and rank(A) == rank(A | B) == r
    cols = {b: {a for a in A if rank((A-{a}) | {b}) == r} for b in B}
    live = [b for b in B if cols[b]]
    edges = [(b, None, None) for b in B if not cols[b]]
    groups = defaultdict(list)
    for b, w in zip(live, greatest([cols[b] for b in live]), strict=True):
        groups[w].append(b)
    tag = object()
    table = {}
    for w, cell in groups.items():
        edges.append((cell[0], None, w))
        for b in cell:
            table[b] = {tag: w}
            for a in A:
                table[b][a] = frozenset(c for c in cell if a == w or
                    rank((A-{w, a}) | {b, c}) < r)
    if not table:
        return edges
    unique = {}
    for b, row in table.items():
        rep = unique.setdefault(tuple(row.values()), b)
        if rep != b:
            edges.append((b, rep, None))

    # Table priorities run in reverse. The artificial group tag comes first.
    def low(batch):
        it = iter(greatest([s for s in batch if tag not in s]))
        return [tag if tag in s else next(it) for s in batch]

    def high(batch):
        it = iter(least([s-{tag} for s in batch if s-{tag}]))
        return [next(it) if s-{tag} else tag for s in batch]

    tree, _ = build(table, list(unique.values()), A | {tag}, low, high, rng)
    edges.extend((b, c, a) for b, c, a in tree if a != tag)
    assert len(edges) == len(B)
    return edges


def candidates(basis, outside, tree, less, rng):
    edges = {b: (b, None) for b in outside}
    for b, c, a in tree:
        if a is not None:
            edges.setdefault(a, (b, c))
    return forest(edges, less, rng) | (set(basis) - edges.keys())
