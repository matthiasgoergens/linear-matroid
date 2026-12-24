"""Certify winners and losers through two nested projections.

Exponential unweighted preprocessing. The comparator orders distinct labels.
"""
from functools import lru_cache
from itertools import combinations
from two_sided import Solver, quota


def subsets(e):
    for k in range(len(e)+1):
        for s in combinations(e, k):
            yield frozenset(s)


def longest(e, rank):
    """Pair or skip single labels. Record all rank-raising singletons."""
    @lru_cache(None)
    def best(s):
        if s == e:
            return (), frozenset()
        ans = None
        for x in e-s:
            pairs, c = best(s | {x})
            jump = rank(s | {x}) > rank(s)
            if ans is None or len(pairs) > len(ans[0]):
                ans = pairs, c | {x} if jump else c
            if not jump:
                continue
            for y in e-s-{x}:
                if rank(s | {y}) == rank(s | {x, y}) == rank(s)+1:
                    pairs, c = best(s | {x, y})
                    if len(pairs)+1 > len(ans[0]):
                        ans = ((x, y),)+pairs, c
        return ans
    return best(frozenset())


def projection(e, rank, c, pairs):
    """Build the quota chain, validating the actual projected ranks."""
    k = c
    rules = []
    for i, (a, b) in enumerate(pairs):
        assert rank(k | {a}) == rank(k | {b}) == rank(k | {a, b}) == rank(k)+1
        rules.append((frozenset(x for x in e-c if rank(k | {x}) == rank(k)), i))
        k |= {a}
    assert rank(k) == rank(e)
    rules.append((e-c, len(pairs)))
    # Optional outside the exclusion class. This also accepts some inputs
    # with independent pairs elsewhere in the matroid.
    for s in subsets(e-c):
        if min(i+len(s-f) for f, i in rules) != rank(c | s)-rank(c):
            raise ValueError('non-nested projection')
    prev, children = frozenset(), ()
    for f, i in rules:
        node = quota(children, f-prev, i if i == len(pairs) else 0, i)
        children, prev = (node,), f
    return node


def prepare(labels, rank):
    e = frozenset(labels)
    pairs, c = longest(e, rank)
    d = e-c-frozenset(x for pair in pairs for x in pair)
    def dual(s):
        return len(s)+rank(e-s)-rank(e)
    return projection(e, rank, c, pairs), projection(e, dual, d, pairs[::-1])


class Oracle(Solver):
    def __init__(self, cheaper):
        super().__init__(None)
        self.cheaper = cheaper

    def compare(self, x, y):
        self.comparisons += 1
        return -1 if self.cheaper(x, y) else 1


def certify(plan, cheaper):
    solver = Oracle(cheaper)
    winners = solver.solve(plan[0], -1)
    losers = solver.solve(plan[1], 1)
    return winners, losers, solver.comparisons
