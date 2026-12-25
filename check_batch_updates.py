"""Check incremental batch feasibility after adaptive complete bipartite splits."""
from collections import Counter
from itertools import combinations, product
from random import Random


def binary_bases(columns):
    def rank(labels):
        pivots = {}
        for x in labels:
            v = columns[x]
            while v:
                i = v.bit_length()
                if i not in pivots:
                    pivots[i] = v
                    break
                v ^= pivots[i]
        return len(pivots)

    labels = range(len(columns))
    r = rank(labels)
    return {frozenset(b) for b in combinations(labels, r) if rank(b) == r}


def closure(labels, edges):
    """Positive-length paths only, so cycles appear on the diagonal."""
    paths = set(edges)
    for k in labels:
        left = [x for x in labels if (x, k) in paths]
        right = [y for y in labels if (k, y) in paths]
        paths.update(product(left, right))
    return paths


def recompute(labels, P, old, new):
    """Build J from scratch, returning None on a cycle and otherwise F."""
    diagonal = {(x, x) for x in labels}
    J = P | old | {(x, z) for x, y in P for u, z in new if u == y}
    paths = closure(labels, J)
    if diagonal & paths:
        return None
    paths |= diagonal
    return paths | {(x, z) for x, y in new for u, z in paths if u == y}


def update(F, L, U):
    if any(x in U and y in L for x, y in F):
        return None
    left = {x for x, y in F if y in L}
    right = {y for x, y in F if x in U}
    return F | set(product(left, right))


def trial(n, bases, rng):
    labels = range(n)
    E = {A: {(x, y) for x in A for y in labels if y not in A
             and ((A - {x}) | {y}) in bases} for A in bases}
    order = rng.sample(labels, n)
    P = set()
    live = {(A, B): recompute(labels, P, E[A], E[B]) for A, B in product(bases, repeat=2)}
    counts = Counter(instances=1, pairs=len(live))
    while True:
        # Choose a still incomparable pair that occurs in many live relations,
        # then surround it with a random sample. Only the split uses the order.
        freq = Counter(edge for F in live.values() for edge in F)
        unknown = [(x, y) for x, y in combinations(labels, 2)
                   if (x, y) not in P and (y, x) not in P]
        if not unknown:
            break
        rng.shuffle(unknown)
        x, y = max(unknown, key=lambda e: freq[e]+freq[e[::-1]])
        sample = {x, y} | {z for z in labels if rng.randrange(3) == 0}
        a, b = sorted([order.index(x), order.index(y)])
        cut = rng.randint(a+1, b)
        L, U = sample.intersection(order[:cut]), sample.intersection(order[cut:])
        P = closure(labels, P | set(product(L, U)))
        counts['splits'] += 1
        wide = len(L) > 1 and len(U) > 1
        for (A, B), F in list(live.items()):
            result = update(F, L, U)
            assert result == recompute(labels, P, E[A], E[B])
            if result is None:
                del live[A, B]
                counts['rejected'] += 1
                counts['wide rejected'] += wide
            else:
                live[A, B] = result
                counts['survived'] += 1
                counts['wide survived'] += wide
                counts['grew'] += result != F
    assert len(live) == 1
    ((A, B),) = live
    assert A == B == min(bases, key=lambda basis: [x not in basis for x in order])
    return counts


if __name__ == '__main__':
    rng = Random(37527)
    total = trial(7, binary_bases(range(1, 8)), rng)
    for r in range(7):
        total.update(trial(6, set(map(frozenset, combinations(range(6), r))), rng))
    for _ in range(200):
        n = rng.randint(3, 7)
        dim = rng.randint(1, n)
        total.update(trial(n, binary_bases([rng.getrandbits(dim) for _ in range(n)]), rng))
    assert total['rejected'] == total['pairs'] - total['instances']
    assert total['wide survived'] and total['wide rejected'] and total['grew']
    print(dict(total))
