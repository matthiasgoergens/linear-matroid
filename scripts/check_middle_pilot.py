"""Exhaust middle samples and active-triple covers on small random lists."""
from collections import Counter
from itertools import product
from random import Random


def subsets(items):
    return [frozenset(x for i, x in enumerate(items) if mask >> i & 1)
            for mask in range(1 << len(items))]


def pilot(lists, sample, descending):
    """Greedily add endpoints while matchable. Return the final assignment."""
    assigned = {}

    def augment(x, seen):
        for y in sorted(sample):
            if y not in seen and x in lists[y]:
                seen.add(y)
                if y not in assigned or augment(assigned[y], seen):
                    assigned[y] = x
                    return True
        return False

    for x in sorted(set().union(*lists), reverse=descending):
        augment(x, set())
    return assigned


def trial(rng, n):
    # Weight order is a permutation of disjoint left and right labels.
    order = rng.sample(range(2*n), 2*n)
    left, right, middle = order[:n], order[n:], range(n)
    X = [{x for x in left if rng.random() < .72} for y in middle]
    Z = [{z for z in right if rng.random() < .72} for y in middle]
    active = [(x, y, z) for y in middle for x in X[y] for z in Z[y] if x >= z]
    samples = subsets(middle)
    F = {S: pilot(X, S, True) for S in samples}
    G = {S: pilot(Z, S, False) for S in samples}
    boxes = []
    for S in samples:
        for y in middle:
            xs, zs = X[y].difference(F[S].values()), Z[y].difference(G[S].values())
            if xs and zs:
                for x, z in product(xs, zs):
                    if min(zs) <= x < z <= max(xs):
                        boxes.append((S, y, x, z))

    stats = Counter(instances=1, samples=len(samples))
    for A, B, K in product(subsets(left), samples, subsets(right)):
        if any(x not in A and y not in B and z not in K for x, y, z in active):
            continue
        stats['covers'] += 1
        false = set()
        for S, y, x, z in boxes:
            if x in A or y in B or z in K:
                continue
            T = S | {y}
            assert y in F[T] and y in G[T]
            i, j = F[T][y], G[T][y]
            assert i in A and j in K and j <= x < z <= i
            false.add((S, y))
            stats['witnesses'] += 1
        # At p=1/2 each (T,y) has at most two preimages (S,y).
        charges = sum(sum(i in A and G[T].get(y) in K for y, i in F[T].items())
                      for T in samples)
        assert sum(y not in S for S, y in false) <= charges
        assert len(false) <= 2*charges
        assert charges <= len(samples)*min(len(A), len(K))
    return stats


if __name__ == '__main__':
    rng = Random(20261230)
    total = Counter()
    for size in (2, 3):
        for _ in range(200):
            total.update(trial(rng, size))
    assert total['witnesses'] > 0
    print(dict(total))
