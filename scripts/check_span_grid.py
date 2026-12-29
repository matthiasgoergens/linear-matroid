"""Exhaustive first-span search with ties and empty ordered buckets."""
from collections import Counter
from itertools import product

from check_span_forecast import matroids


def prefix(known, j):
    return sum(1 << y for y, by in known.items() if by <= j)


def spanned(rank, mask, x):
    return rank[mask | (1 << x)] == rank[mask]


def profile(rank, known, n, k):
    cuts = [prefix(known, j) for j in range(k+1)]
    return tuple(next(j for j, mask in enumerate(cuts) if spanned(rank, mask, x))
                 for x in range(n))


def run(rank, buckets, k, profiles, truth, stats):
    n = len(buckets)
    full = dict(enumerate(buckets))
    known = {}
    pending = set(range(n))
    lower, upper = [0]*n, [k]*n
    expires = set()
    weights = dict.fromkeys(profiles, 1)
    while pending:
        x = min(pending, key=lambda y: (lower[y], y))
        a = lower[x]
        assert a < buckets[x] <= upper[x]
        before = prefix(known, a)
        assert rank[before] == rank[prefix(full, a)]
        if spanned(rank, before, x):
            assert truth[x] <= a
            pending.remove(x)
            if x in expires:
                expires.remove(x)
                stats['expired'] += 1
            stats['discard'] += 1
            continue
        assert x not in expires
        weights = {t:w for t, w in weights.items() if a < t[x] <= upper[x]}
        assert truth in weights
        total = sum(weights.values())
        votes = Counter()
        for t, w in weights.items():
            votes[t[x]] += w
        seen = 0
        for z in sorted(votes):
            seen += votes[z]
            if 8*seen >= 7*total:
                break
        if buckets[x] < z:
            upper[x] = z-1
            weights = {t:w for t, w in weights.items() if t[x] < z}
            assert 8*sum(weights.values()) < 7*total
            stats['left'] += 1
        elif buckets[x] == z:
            known[x] = z
            pending.remove(x)
            stats['hit'] += 1
        else:
            lower[x] = z
            weights = {t:w*(4 if t[x] > z else 1) for t, w in weights.items()}
            assert 8*sum(weights.values()) <= 11*total
            if truth[x] <= z:
                expires.add(x)
            else:
                stats['boosted'] += 1
            stats['right'] += 1
        assert truth in weights
    assert not expires
    assert profile(rank, known, n, k) == truth
    for x, bx in full.items():
        earlier = prefix(full, bx-1)
        nonloop = rank[earlier | (1 << x)] > rank[earlier]
        assert (truth[x] == bx) == nonloop
        assert (known.get(x) == truth[x]) == nonloop
        stats['slice nonloops'] += nonloop
    stats['runs'] += 1


if __name__ == '__main__':
    stats = Counter()
    for n in range(1, 5):
        for rank in matroids(n):
            stats['matroids'] += 1
            for k in range(1, 4):
                laws = {b:profile(rank, dict(enumerate(b)), n, k)
                        for b in product(range(1, k+1), repeat=n)}
                profiles = set(laws.values())
                for buckets, truth in laws.items():
                    run(rank, buckets, k, profiles, truth, stats)
    print('through four labels, three buckets', stats)
    # With at most three buckets no true profile needed a boost in
    # these runs. Use eight buckets to exercise the other right branch.
    extra = Counter()
    for rank in matroids(2):
        laws = {b:profile(rank, dict(enumerate(b)), 2, 8)
                for b in product(range(1, 9), repeat=2)}
        profiles = set(laws.values())
        for buckets, truth in laws.items():
            run(rank, buckets, 8, profiles, truth, extra)
    assert extra['boosted'] > 0
    print('two labels, eight buckets', extra)
