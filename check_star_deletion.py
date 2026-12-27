"""One exact descent step on every subgraph of K(3,2), including isolated vertices."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import factorial

D = 2
rows = range(3)
cols = range(3, 5)
vertices = range(5)
possible = tuple(product(rows, cols))


def subsets(items):
    for bits in product((False, True), repeat=len(items)):
        yield tuple(e for e, take in zip(items, bits) if take)


@lru_cache(None)
def pivots(edges):
    """Counts over all orders in the thinned graph."""
    adj = [set() for _ in vertices]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    counts = Counter()
    for order in permutations(vertices):
        live = set(vertices)
        victims = set()
        for v in order:
            if v in live:
                victims.update(live & adj[v])
                live.remove(v)
                live.difference_update(adj[v])
        counts[frozenset(victims)] += 1
    return counts


@lru_cache(None)
def law(kept):
    counts = Counter()
    for thinned in subsets(kept):  # Equal probabilities at rate 1/2.
        counts.update(pivots(thinned))
    assert sum(counts.values()) == factorial(len(vertices)) * 2**len(kept)
    return counts


def valid(edges, deleted):
    return all(j in deleted or sum(i not in deleted for i, c in edges if c == j) <= 2
               for j in cols)


def audit(edges, a, benchmarks):
    kept = tuple((i, j) for i, j in edges if a[i]+a[j] < D)
    stars = [set(rows) | {j} for j in cols
             if all((i, j) in kept for i in rows) and sum(a[i] for i in rows)+a[j] < D]
    loads = [0] * len(vertices)
    mass = 0
    for victims, count in law(kept).items():
        u = set(victims)
        for star in stars:
            if u.isdisjoint(star):
                u.update(star)
        for v in u:
            loads[v] += count
        mass += count

        scores = [D if v in u else a[v] for v in vertices]
        cost = 0
        for t in range(1, D+1):
            deleted = {i for i in rows if 3*scores[i] >= t}
            deleted.update(j for j in cols if scores[j] > D-t)
            assert valid(edges, deleted)
            cost += len(deleted)
        assert cost <= 3*sum(scores[i] for i in rows) + sum(scores[j] for j in cols)

    for b in benchmarks:
        debit = sum(loads[v]*(b[v]-a[v]) for v in vertices)
        # Even charging only kept edges suffices. Multiply by mass to clear
        # the denominator; 4D times the thinning rate is 2D.
        unpaid = sum(b[i]+b[j] == 0 for i, j in kept)
        assert sum(loads) <= 4*debit + 2*D*mass*unpaid, (edges, a, b)


if __name__ == '__main__':
    cases = tests = 0
    for graph in subsets(possible):
        choices = [b for b in product((0, D), repeat=len(vertices))
                   if valid(graph, {v for v in vertices if b[v]})]
        for state in product(range(D+1), repeat=len(vertices)):
            audit(graph, state, choices)
            cases += 1
            tests += len(choices)
    print(f'{cases} graph/state pairs passed rounding and {tests} benchmark checks.')
