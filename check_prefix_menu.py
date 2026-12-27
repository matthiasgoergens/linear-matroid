"""Exhaustive small-order check for PREFIX_MENU.md. Selection is a stand-in."""
from itertools import permutations
from math import factorial
from random import Random


def grid(order, b):
    w = [None] * len(order)
    for i, x in enumerate(order):
        w[x] = i // b
    return tuple(w)


def run(order, b, proposals):
    n = len(order)
    rank = {x: i for i, x in enumerate(order)}
    pivots, gaps = [], [[]]
    live = proposals.copy()
    target = grid(order, b)
    initial = sum(live.values())
    misses = 0
    for x in range(n):
        votes = [0] * len(gaps)
        for p, mass in live.items():
            keys = [p[y] for y in pivots]
            assert all(a < c for a, c in zip(keys, keys[1:]))
            first = sum(v < p[x] for v in keys)
            last = sum(v <= p[x] for v in keys)
            assert last - first <= 1
            votes[first] += mass
            if first < last:
                votes[last] += mass
        while True:
            total = sum(votes)
            assert total > 0
            i = 0
            acc = votes[0]
            while 2 * acc < total:
                i += 1
                acc += votes[i]
            if i and rank[x] < rank[pivots[i-1]]:
                votes[i:] = [0] * (len(votes)-i)
            elif i < len(pivots) and rank[x] > rank[pivots[i]]:
                votes[:i+1] = [0] * (i+1)
            else:
                break
            misses += 1
            assert 2 * sum(votes) <= total
        gaps[i].append(x)
        if len(gaps[i]) == 2*b+1:
            # Only the median and its two unordered sides are used.
            a = sorted(gaps[i], key=rank.get)
            pivots.insert(i, a[b])
            gaps[i:i+1] = [sorted(a[:b]), sorted(a[b+1:])]
        if pivots:
            assert min(map(len, gaps)) >= b
        sequence = []
        for j, gap in enumerate(gaps):
            sequence.append(gap)
            if j < len(pivots):
                sequence.append([pivots[j]])
        # Require only the certified relations between parts.
        live = {p: mass for p, mass in live.items()
                if all(max(p[y] for y in u) <= min(p[y] for y in v)
                       for u, v in zip(sequence, sequence[1:]))}
        assert target in live
        assert (1 << misses) * live[target] <= (1 << (x+1)) * initial
    final = tuple(y for group in sequence for y in sorted(group, key=rank.get))
    assert final == order
    assert len(pivots)*(b+1) <= n
    return misses


def check():
    count = most = 0
    for n in range(1, 9):
        labels = tuple(range(n))
        alternates = [labels[i:] + labels[:i] for i in range(n)]
        for b in range(1, n+1):
            menu = {grid(a, b): (1 << i) for i, a in enumerate(alternates)}
            for order in permutations(labels):
                candidates = menu.copy()
                candidates.setdefault(grid(order, b), 1)
                most = max(most, run(order, b, candidates))
                count += 1
    assert count == sum(n * factorial(n) for n in range(1, 9))
    print(f"{count} exhaustive order/size cases, maximum {most} missed medians")
    rng = Random(1943)
    most = 0
    for _ in range(200):
        n = rng.randrange(30, 141)
        b = rng.randrange(1, 9)
        order = tuple(rng.sample(range(n), n))
        candidates = {grid(rng.sample(range(n), n), b): 1 for _ in range(20)}
        candidates[grid(order, b)] = 1
        most = max(most, run(order, b, candidates))
    print(f"200 random cases, maximum {most} missed medians")


if __name__ == '__main__':
    check()
