"""Exhaust all available distinct nominee batches and reachable two-copy minors."""
from itertools import product, combinations, permutations
from collections import Counter
from check_half_elimination import independent


def visit(family, stats, seen):
    if family in seen:
        return
    seen.add(family)
    stats['states'] += 1
    f = max(family)
    n = len(f)
    if not n:
        return
    labels = range(n)

    def shift(v, a, b):
        w = list(v)
        w[a] -= 1
        w[b] += 1
        return tuple(w)

    edges = [(a, b) for a in labels for b in labels
             if a != b and shift(f, a, b) in family]
    pairs = [(a, b) for a, b in edges if f[a] == 2 and f[b] == 0
             and not any((i == a and j < b)
                         for i, j in edges)]
    assert 1 not in f
    if not pairs:
        assert len(family) == 1
    choices = [[None] + [p for p in pairs if p[1] == b]
               for b in sorted({b for a, b in pairs})]
    for selected in product(*choices):
        batch = [p for p in selected if p is not None]
        if not batch:
            continue
        s = {i for p in batch for i in p}
        stats['batches'] += 1
        stats['nonadjacent'] += any(b > a + 1 for a, b in batch)
        stats['multiple'] += len(batch) > 1
        h = tuple(1 if i in s else f[i] for i in labels)
        assert h in family
        for a, b in batch:
            assert shift(h, b, a) in family
        for i in s:
            best = max([i] + [j for j in s if shift(h, j, i) in family])
            assert best == dict(batch).get(i, i)
        descend(family, s, f, stats, seen)


def descend(family, s, f, stats, seen):
    def outside(v):
        return tuple(x for i, x in enumerate(v) if i not in s)
    child = frozenset(outside(v) for v in family if all(v[i] == 1 for i in s))
    assert max(child) == outside(f)
    visit(child, stats, seen)


def check():
    stats = Counter()
    seen = set()
    types = set()
    # Put an arbitrary basis in standard coordinates, then relabel.
    for tail in product(range(8), repeat=3):
        for cols in set(permutations((1, 2, 4) + tail)):
            types.add(tuple(tuple(int(i in t) for i in range(6))
                            for t in combinations(range(6), 3)
                            if independent(cols[i] for i in t)))
    for bases in types:
        visit(frozenset(tuple(x+y for x, y in zip(u, v))
                        for u, v in product(bases, repeat=2)), stats, seen)
    print(len(types), stats)


if __name__ == '__main__':
    check()
