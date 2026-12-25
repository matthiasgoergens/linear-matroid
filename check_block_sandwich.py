"""Weighted probes against block maxima on small binary matroids.

Indices are hidden costs. Only boundary tests use them in the procedure.
The final block has implicit maximum infinity and starts empty.
"""
from collections import Counter
from random import Random
from check_batch_updates import binary_bases


def trial(columns, blocks, b):
    n = len(columns)
    bases = binary_bases(columns)
    stats = Counter(instances=1)

    def winner(order):
        return min(bases, key=lambda A: [x not in A for x in order])

    optimum = winner(range(n))
    maxima = list(map(max, blocks)) + [n]
    blocks.append(set())
    original = list(map(len, blocks))
    initial_u = n-sum(original)
    bounds = {x: (1, len(blocks)) for x in set(range(n)).difference(*blocks)}
    while True:
        stats['passes'] += 1
        index = {x: j for j, block in enumerate(blocks, 1) for x in block}
        S = set(index)
        u = len(bounds)
        assert S.isdisjoint(bounds) and len(S)+u == n
        assert all(lo < hi for lo, hi in bounds.values())
        weights = dict.fromkeys(bases, 1)
        misses = Counter()
        pinned = set()
        for x, (lo, hi) in bounds.items():
            forecast = {A: max((index[y] for y in A & S if ((A-{y}) | {x}) in bases),
                               default=0) for A in bases if x not in A}
            before = sum(weights.values())
            for _ in range(b):
                votes = Counter()
                for A, j in forecast.items():
                    if lo <= j <= hi and lo < hi:
                        votes[j] += weights[A]
                if not votes:
                    break
                remaining = sum(votes.values())
                for j in sorted(votes):
                    remaining -= 2*votes[j]
                    if remaining <= 0:
                        break
                for i in (j-1, j):
                    if lo <= i < hi:
                        stats['comparisons'] += 1
                        if x < maxima[i-1]:
                            hi = i
                        else:
                            lo = i+1
            bounds[x] = lo, hi
            real = 1 + sum(y < x for y in maxima)
            assert lo <= real <= hi
            if lo == hi:
                pinned.add(x)
            else:
                for A, j in forecast.items():
                    if lo <= j <= hi:
                        weights[A] *= 1 + (1 << b)
                        misses[A] += 1
                        stats['boosts'] += 1
            assert sum(weights.values()) <= 2*before
        assert all(b*m <= n+u for m in misses.values())

        def completion(late, reverse=False):
            # True internal sample order is for verification only.
            def key(x):
                if x in S:
                    return index[x], 0, -x if reverse else x
                return bounds[x][late], 1 if late else -1, x
            return winner(sorted(range(n), key=key))

        early, late = completion(False), completion(True)
        assert early & S <= optimum & S <= late & S
        # Per-block counts can be read without the internal order.
        for mode, B in enumerate((early, late)):
            other = completion(mode, reverse=True)
            assert all(len(B & group) == len(other & group) for group in blocks)
        width = len((late - early) & S)
        assert width <= len(pinned) + misses[late] <= len(pinned) + (n+u)//b
        stats['pins'] += len(pinned)
        stats['positive widths'] += width > 0
        stats['width exceeds pins'] += width > len(pinned)
        if b*len(pinned) <= n:
            assert b*width <= 3*n
            keep = set()
            for group, old in zip(blocks, original):
                if len(group) <= (b+1)*old:
                    keep.update(group)
                elif old:
                    stats['skipped nonempty original'] += 1
            mandatory = early & keep
            forbidden = keep - late
            left = set(range(n)) - mandatory - forbidden
            assert b*len(left) <= (b+1)*initial_u + 3*n
            # Enumerate the residual minor after fixing both sets.
            feasible = [A for A in bases if mandatory <= A and A.isdisjoint(forbidden)]
            answer = min(feasible, key=lambda A: [x not in A for x in sorted(left)])
            assert answer == optimum
            break

        stats['absorptions'] += 1
        for x in pinned:
            j, _ = bounds.pop(x)
            stats['tail absorbed'] += j == len(blocks)
            blocks[j-1].add(x)
    assert stats['passes'] <= b
    assert stats['comparisons'] <= 2*b*b*n
    return stats


if __name__ == '__main__':
    rng = Random(72035)
    total = Counter()
    for _ in range(1000):
        n = rng.randint(4, 12)
        dim = rng.randint(1, n)
        columns = [rng.getrandbits(dim) for _ in range(n)]
        sample = sorted(rng.sample(range(n), rng.randint(1, n-1)))
        blocks = []
        for x in sample:
            if not blocks or rng.randrange(2):
                blocks.append(set())
            blocks[-1].add(x)
        total.update(trial(columns, blocks, rng.randint(1, 10)))
    assert total['absorptions'] and total['boosts'] and total['width exceeds pins']
    print(dict(total))
