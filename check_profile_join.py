"""Fixed injection for local and residual rank intervals after a two-sided lift."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

from check_profile_thinning import improving, scan, greedy, vamos


def run(cols, order, B, masks):
    # Reindex by actual cost so containment is ordinary integer comparison.
    labels = list(range(len(order)))
    B = {order.index(b) for b in B}

    @lru_cache(None)
    def value(A):
        V = {order[i] for i in A}
        return vamos(V) if cols is None else len(greedy(cols, (), V))

    def rank(A):
        return value(frozenset(A))

    @lru_cache(None)
    def intervals(A):
        return [(x, b) for b, x in improving(rank, labels, A, set()).items()]

    old = intervals(frozenset(B))
    original = dict(old)
    G = scan(rank, set(), labels)
    stats = Counter()
    for mask in masks:
        Z = {i for i in labels if mask >> i & 1}
        R = B-Z
        sub = sorted(Z)
        local = [(x, b) for b, x in improving(rank, sub, B & Z, R).items()]
        free = scan(rank, R, sub)
        U, W = B - R - free, free - B
        assert {b for x, b in local} == U and {x for x, b in local} == W
        X = scan(rank, B-U, labels)
        assert X.isdisjoint(B) and len(X) == len(U)
        J = scan(rank, set(), sorted(B | X))
        forced = (J & B) | scan(rank, J & B, labels)
        stats['forced differs'] += J != forced
        assert len(J-G) == len(B-G) - len(local), (cols, order, B, Z, U, W, X, J, G)
        joined = intervals(frozenset(J))
        wanted = local + joined
        for i, j in combinations(labels, 2):
            def count(arcs):
                return sum(x <= i and j <= b for x, b in arcs)
            assert count(wanted) <= count(old)
            stats['rectangles'] += 1
        # Pair displaced rows with the free winners of the projection
        # contracting B-U. The residual intervals keep their left endpoints.
        projected = improving(rank, [x for x in labels if x not in B-U], U, B-U)
        assert projected.keys() == U and set(projected.values()) == X
        images = [projected[b] for x, b in local] + [x for x, b in joined]
        assert len(set(images)) == len(images)
        for (x, b), y in zip(wanted, images):
            assert y in original and y <= x < b <= original[y], (
                cols, order, B, Z, U, W, X, J, old, local, joined, projected, (x,b), y)
            stats['intervals'] += 1
            stats['strict containments'] += y < x or b < original[y]
        stats['samples'] += 1
        stats['both'] += bool(local and joined)
        stats['distinct lifts'] += W != X
    return stats


if __name__ == '__main__':
    # Forcing the retained old rows need not reproduce J. Here X={1},
    # J={1,2} but forcing {2} in the whole matroid returns {0,2}.
    example = run([2, 3, 1, 2], list(range(4)), {2, 3}, [0b0110])
    assert example['forced differs'] == 1
    stats = Counter()
    rng = Random(34221)
    for _ in range(10000):
        n = rng.randrange(5, 15)
        dim = n//2
        cols = [rng.getrandbits(dim) for _ in range(n)]
        B = greedy(cols, (), rng.sample(range(n), n))
        stats.update(run(cols, rng.sample(range(n), n), B, [rng.getrandbits(n)]))
    for _ in range(3000):
        B = scan(vamos, set(), rng.sample(range(8), 8))
        stats.update(run(None, rng.sample(range(8), 8), B, [rng.getrandbits(8)]))
    print('random', stats, flush=True)
    for r in range(1, 5):
        for basis in combinations(range(5), r):
            for extras in product(range(1 << r), repeat=5-r):
                it = iter(extras)
                cols = [1 << basis.index(i) if i in basis else next(it) for i in range(5)]
                stats.update(run(cols, list(range(5)), basis, range(32)))
    print('total', stats)
