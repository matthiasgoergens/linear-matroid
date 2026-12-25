"""Insert an unordered batch into an already solved matroid restriction.

Only greatest (one maximum per set in a batch) and before (a strict
cheaper-than comparison) inspect the priorities. All orders used in
unweighted rank computations are arbitrary. Rank computations and storage
can be exponential in the largest relevant circuit component.
"""
from itertools import combinations

INITIAL = object()


def _circuits(rank, labels):
    """Enumerate circuits within each component, using only unweighted ranks."""
    basis = set()
    for x in labels:
        if rank(basis | {x}) > len(basis):
            basis.add(x)

    # Fundamental circuits of an arbitrary basis connect each component.
    neighbours = {x: set() for x in labels}
    for x in labels-basis:
        for y in basis:
            if rank((basis-{y}) | {x}) == len(basis):
                neighbours[x].add(y)
                neighbours[y].add(x)
    unseen = set(labels)
    while unseen:
        component = set()
        todo = [unseen.pop()]
        while todo:
            x = todo.pop()
            component.add(x)
            fresh = unseen & neighbours[x]
            unseen.difference_update(fresh)
            todo.extend(fresh)
        for size in range(1, len(component)+1):
            for subset in combinations(component, size):
                d = frozenset(subset)
                if rank(d) < size and all(rank(d-{x}) == size-1 for x in d):
                    yield d


def births(rank, U, C, B, greatest, before=None):
    """Map each circuit ever seen on C to its first U pivot or INITIAL.

    U and C are disjoint sets of labels. B is the unordered optimum on U.
    INITIAL is reserved and must not be a label. By default strict
    comparisons between pivots are batched as two-element maxima.
    Supplying before instead makes these comparisons explicitly.
    """
    U, C, B = set(U), set(C), set(B)
    if U & C or not B <= U or INITIAL in U | C:
        raise ValueError("invalid ground set or basis")
    events = {d: INITIAL for d in _circuits(rank, C)}
    final = {}
    for d in _circuits(lambda a: rank(B | a)-len(B), C):
        final.setdefault(len(d), set()).add(d)
    groups = {}
    size = 1
    limit = max(final, default=1)
    while size <= limit:
        candidates = final.get(size, set()).copy()
        if size == 1:
            candidates.update(frozenset([x]) for x in C)
        else:
            # A circuit that disappears must be covered by smaller
            # circuits all born at its first rank drop after birth.
            for group in groups.values():
                candidates.update(map(frozenset, combinations(group, size)))

        supports = {}
        previous = {}
        for d in candidates:
            if rank(d) < size:
                continue
            c = next(iter(d))
            a = d-{c}
            # U labels that stop winning after contracting a are precisely
            # the positive birth pivots witnessed by subsets of a.
            previous[d] = {p for e, p in events.items() if e < d}
            basis = B - {p for e, p in events.items() if e <= a}
            fixed = basis | a
            if rank(fixed | {c}) > len(fixed):
                continue
            support = {x for x in basis if rank((fixed-{x}) | {c}) == len(fixed)}
            assert support
            supports[d] = support

        if supports:
            pivots = dict(zip(supports, greatest(list(supports.values())), strict=True))
            # Reject if dependence of a proper subset has already
            # intervened. A tie also rules out a new minimal circuit.
            pairs = list({(p, y) for d, p in pivots.items() for y in previous[d] if y != p})
            if not pairs:
                earlier = set()
            elif before is None:
                maxima = greatest([{p, y} for p, y in pairs])
                earlier = {pair for pair, z in zip(pairs, maxima, strict=True) if z == pair[1]}
            else:
                earlier = {(p, y) for p, y in pairs if before(p, y)}
            for d, pivot in pivots.items():
                if all((pivot, y) in earlier for y in previous[d]):
                    events[d] = pivot
                    group = groups.setdefault(pivot, set())
                    group.update(d)
                    limit = max(limit, len(group))
        size += 1
    return events


def prepare(rank, U, C, B, greatest, before=None):
    """Return a comparison-free query(keep, contract) on disjoint subsets of C.

    The rest of C is deleted. Only free winners are returned.
    """
    B, C = frozenset(B), frozenset(C)
    events = births(rank, U, C, B, greatest, before)
    pairs = set()
    for d, p in events.items():
        labels = d if p is INITIAL else d | {p}
        pairs.update(frozenset(pair) for pair in combinations(labels, 2))
    later = dict(zip(pairs, greatest(list(pairs)), strict=True)) if pairs else {}

    def query(keep, contract=frozenset()):
        keep, contract = frozenset(keep), frozenset(contract)
        active = keep | contract
        if keep & contract or not active <= C:
            raise ValueError("expected disjoint subsets of the incoming batch")
        losers = set()
        for d, p in events.items():
            if d <= active:
                test = d - contract
                if p is not INITIAL:
                    test = test | {p}
                if test:
                    it = iter(test)
                    last = next(it)
                    for x in it:
                        last = later[frozenset((last, x))]
                    losers.add(last)
        return set((B | keep) - losers)

    return query


def insert(rank, U, C, B, greatest, before=None):
    """Return the exact minimum basis of U union C."""
    return prepare(rank, U, C, B, greatest, before)(C)
