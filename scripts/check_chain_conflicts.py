"""Check disjoint slot intervals and median queries for a sorted sample.

All distances below count disagreements on the sample, not the full basis.
"""
from collections import Counter, defaultdict
from itertools import combinations
from random import Random
from check_batch_updates import binary_bases


def intervals(labels, bases, sample):
    """Inclusive slot bounds. Slot i has exactly i sample labels before it."""
    idx = {x: i for i, x in enumerate(sample)}
    outside = set(labels) - idx.keys()
    result = {}
    for A in bases:
        edges = [(x, y) for x in A for y in labels if y not in A
                 and ((A - {x}) | {y}) in bases]
        if any(x in idx and y in idx and idx[x] > idx[y] for x, y in edges):
            continue
        bounds = {}
        for x in outside:
            lo = max((idx[b]+1 for b, y in edges if y == x and b in idx), default=0)
            hi = min((idx[y] for b, y in edges if b == x and y in idx), default=len(sample))
            assert lo <= hi
            bounds[x] = lo, hi
        result[A] = bounds
    return result


def trial(n, bases, order, sample, radius):
    labels = range(n)
    S = set(sample)
    outside = set(labels) - S
    windows = intervals(labels, bases, sample)
    optimum = min(bases, key=lambda A: [x not in A for x in order])
    assert optimum in windows
    stats = Counter(instances=1)
    far = {}
    for A, B in combinations(windows, 2):
        separators = {}
        for x in outside:
            a, b = windows[A][x]
            c, d = windows[B][x]
            if b < c or d < a:
                # Compare x with sample[i]. An earlier slot is <= i and
                # a later slot is > i, for every slot of the two intervals.
                i = min(b, d)
                assert 0 <= i < len(sample)
                separators[x] = i
        distance = len(S & (A ^ B))
        assert len(separators) >= distance
        stats['pairs'] += 1
        stats['tight positive'] += len(separators) == distance > 0
        if distance > radius:
            far[A, B] = separators

    live = set(windows)
    asked = set()
    while far:
        votes = defaultdict(list)
        for separators in far.values():
            for x, i in separators.items():
                votes[x].append(i)
        x = max(votes, key=lambda x: len(votes[x]))
        m = len(votes[x])
        assert m*len(outside) >= (radius+1)*len(far)
        i = sorted(votes[x])[m//2]
        assert (x, i) not in asked
        asked.add((x, i))
        earlier = order.index(x) < order.index(sample[i])
        if earlier:
            live = {A for A in live if windows[A][x][0] <= i}
        else:
            live = {A for A in live if windows[A][x][1] > i}
        assert optimum in live
        far = {(A, B): sep for (A, B), sep in far.items() if A in live and B in live}
        assert 2*sum(x in sep for sep in far.values()) <= m
        stats['queries'] += 1
        stats['multiple votes'] += m > 1
        stats['distinct separators'] += len(set(votes[x])) > 1
    assert all(len(S & (A ^ B)) <= radius for A, B in combinations(live, 2))
    return stats


if __name__ == '__main__':
    rng = Random(1572)
    total = Counter()
    for j in range(500):
        n = rng.randint(3, 9)
        if j % 5 == 0:
            bases = set(map(frozenset, combinations(range(n), n//2)))
        else:
            dim = rng.randint(1, n)
            bases = binary_bases([rng.getrandbits(dim) for _ in range(n)])
        order = rng.sample(range(n), n)
        S = set(rng.sample(range(n), rng.randint(1, n-1)))
        sample = [x for x in order if x in S]
        total.update(trial(n, bases, order, sample, rng.randrange(min(3, len(S)))))
    assert total['tight positive'] and total['distinct separators']
    print(dict(total))
