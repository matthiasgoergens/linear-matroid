"""Check one-pass proxy reversals, using small samples to force failures.

True rank names occurrences. Arbitrary blocks model tree partitions. Every
external violation pays directly, leaving the width estimate to SharedReps.
The only comparisons used for propagation are within sampled blocks and
public ties. The audit computes unseen offers and close masses separately.
"""
from collections import Counter
from itertools import combinations
from random import Random


def trial(rng, stats, overlap=False):
    n = rng.randrange(16, 65)
    labels = range(n)
    b = rng.choice([2, 3, 4])
    length = rng.randrange(1, 5)
    trees = []
    for _ in range(12):
        order = rng.sample(labels, rng.randrange(n // 2, n + 1))
        width = rng.randrange(3, n)
        blocks = [sorted(order[i:i+width]) for i in range(0, len(order), width)]
        trees.append({x: block for block in blocks for x in block})
    draws = ([rng.sample(trees, rng.randint(1, 5)) for _ in range(12)]
             if overlap else [[tree] for tree in trees])
    samples = [[tree for draw in rng.choices(draws, k=2) for tree in draw]
               for _ in range(3)]
    pred = [{x} for x in labels]
    for batch in samples:
        for tree in batch:
            for x, block in tree.items():
                pred[x].update(y for y in block if y < x)
    tie = rng.randrange(1, 6)
    for x in labels:
        pred[x].update(range(x - x % tie, x))
        for y in list(pred[x] - {x}):
            pred[x].update(pred[y])

    def move(batch, sign):
        retained = set(rng.sample(labels, n // (2*b)))

        def offer(tree, x):
            block = tree.get(x, [x])
            return min((sign*y for y in block if y in retained and sign*y >= sign*x),
                       default=n)

        reps = [min(offer(tree, x) for tree in batch) for x in labels]
        charges = []
        for draw in draws:
            paid = set()
            for tree in draw:
                for x, block in tree.items():
                    window = [y for y in block[::sign] if sign*y >= sign*x][:length]
                    if offer(tree, x) < reps[x]:
                        paid.add(x)
                        stats['offer'] += 1
                    elif len(window) == length and retained.isdisjoint(window):
                        paid.add(x)
                        stats['gap'] += 1
            charges.append(paid)
        return [sign*r for r in reps], charges

    up, left = move(samples[1], 1)
    down, right = move(samples[2], -1)
    key = [max(down[y] for y in pred[x]) for x in labels]
    assert len(set(key)) <= n // b + 1
    # A valid tie order, randomising labels with equal predecessor counts.
    proxy = [(key[x], len(pred[x]), rng.random(), x) for x in labels]
    assert all(proxy[y] <= proxy[x] for x in labels for y in pred[x])
    close, mass, paid = Counter(), Counter(), Counter()
    for draw, a, c in zip(draws, left, right):
        seen, near = set(), set()
        for tree in draw:
            live = tree.keys() - a - c
            for x, y in combinations(sorted(tree), 2):
                seen.add((x, y))
                if tree[x] is tree[y]:
                    block = tree[x]
                    if block.index(y) - block.index(x) + 1 < 2*length:
                        near.add((x, y))
                    elif x in live and y in live:
                        assert up[x] < down[y]
                        stats['long'] += 1
                elif x in live and y in live and up[x] >= down[y]:
                    a.add(x)
        mass.update(seen)
        close.update(near)
        paid.update(a | c)
    for (x, y), count in mass.items():
        if proxy[y] >= proxy[x]:
            continue
        assert count <= close[x, y] + paid[x] + paid[y]
        if close[x, y] >= 3:
            assert all(y not in tree.get(x, ()) for tree in samples[0])
            stats['miss'] += 1
        else:
            stats['bound'] += 1
    stats['trials'] += 1


if __name__ == '__main__':
    rng = Random(870)
    stats = Counter()
    for _ in range(500):
        trial(rng, stats)
    assert all(stats[k] for k in ('long', 'offer', 'gap', 'miss', 'bound'))
    print(dict(stats))
    stats.clear()
    for _ in range(500):
        trial(rng, stats, overlap=True)
    assert all(stats[k] for k in ('long', 'offer', 'gap', 'miss', 'bound'))
    print("overlapping", dict(stats))
