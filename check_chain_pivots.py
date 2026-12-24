"""Test every pivot chain at each visited state, then choose one uniformly."""
from collections import Counter
from chain_pivots import dilworth, layers, solve, positions
from itertools import combinations
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_cyclic_split import subsets


def frontier_colors(e, pred, rank):
    bad = {x: set() for x in e}
    for s in subsets(e):
        if all(pred[x] <= s for x in s):
            for x, y in combinations([x for x in e-s if pred[x] <= s], 2):
                if rank(s | {x}) != rank(s | {y}):
                    bad[x].add(y)
                    bad[y].add(x)
    color = {}
    for x in sorted(e):
        used = {color[z] for z in bad[x] if z in color}
        color[x] = next(i for i in range(len(e)) if i not in used)
    return color


def merge(a, b, cheaper):
    """Split the shorter chain at its median, binary search in the other."""
    if len(b) < len(a):
        a, b = b, a
    if not a:
        return b
    m = len(a)//2
    lo, hi = 0, len(b)
    while lo < hi:
        mid = (lo+hi)//2
        if cheaper(b[mid], a[m]):
            lo = mid+1
        else:
            hi = mid
    return (merge(a[:m], b[:lo], cheaper) + [a[m]]
            + merge(a[m+1:], b[lo:], cheaper))


def trial(pivots, paths, packet, rank, winners, cheaper):
    before = {x: set(pivots[:i]) for i, x in enumerate(pivots)}
    for path in paths:
        if path is pivots:
            continue
        seen = set()
        for x in merge(path, pivots, cheaper):
            if x in before:
                before[x].update(seen)
            else:
                seen.add(x)
    accept, reject = set(), set()
    for x, earlier in before.items():
        base = frozenset(winners | earlier)
        if rank(base | {x}) > rank(base):
            accept.update(packet[x] & earlier)
            accept.add(x)
        else:
            reject.update(packet[x]-earlier)
    return accept, reject


def check(order, pred, color, rank, rng, totals):
    pos = {x: i for i, x in enumerate(order)}
    calls = 0

    def cheaper(x, y):
        nonlocal calls
        calls += 1
        return pos[x] < pos[y]

    optimum = scan(rank, frozenset(), order)
    active = set(order)
    winners = set()
    q = len(set(color.values()))
    totals['cases'] += 1

    def trace(live, j, m, earlier, yes, no, levels):
        for x, before in earlier.items():
            assert before == {y for y in live if pos[y] < pos[x]}
        assert yes <= optimum and not no & optimum
        totals['deterministic rounds'] += 1
        totals['far narrow'] += sum(i < j-2 for i in levels)
        totals['wider'] += sum(i > j for i in levels)

    calls = 0
    assert solve(pred, color, rank, cheaper, trace) == optimum
    totals['deterministic comparisons'] += calls
    while active:
        layer, packet = layers(active, pred, color)
        j = max(layer, key=lambda k: len(layer[k])**2 << k)
        parts = {i: dilworth(s, pred)[1] for i, s in layer.items()}
        paths = [p for chains in parts.values() for p in chains]
        assert all(len(parts[i]) < q * (2 << i) for i in parts)
        assert all(pos[x] < pos[y] for p in paths for x, y in zip(p, p[1:]))
        trials = []
        for pivots in parts[j]:
            calls = 0
            yes, no = trial(pivots, paths, packet, rank, winners, cheaper)
            assert yes <= optimum and not no & optimum
            assert set(pivots) <= yes | no <= active
            trials.append((yes, no, calls))
        progress = sum(len(a)+len(b) for a, b, _ in trials)
        assert 8*q*progress >= len(layer[j])*len(trials)
        totals['layers_max'] = max(totals['layers_max'], len(layer))
        totals['steps'] += 1
        totals['trials'] += len(trials)
        yes, no, cost = rng.choice(trials)
        totals['sampled_comparisons'] += cost
        winners |= yes
        active -= yes | no
    assert winners == optimum


if __name__ == '__main__':
    rng = Random(487)
    for _ in range(1000):
        a, b = [], []
        for x in range(rng.randrange(100)):
            rng.choice((a, b)).append(x)
        bits = rng.randrange(9)
        calls = []
        def less(x, y):
            calls.append(1)
            return x < y
        assert positions(a, b, bits, less) == [sum(x < y for x in a) for y in b]
        assert len(calls) <= (len(a) >> bits) + (1+bits)*len(b)
    totals = Counter()
    for i in range(2000):
        n = 8 if i % 4 == 0 else rng.randrange(1, 10)
        cols = [rng.getrandbits(rng.randrange(6)) for _ in range(n)]
        table = {s: vamos(s) if i % 4 == 0 else len(greedy(cols, (), s))
                 for s in subsets(frozenset(range(n)))}
        order = rng.sample(range(n), n)
        pred = {}
        prob = rng.random()
        for j, x in enumerate(order):
            earlier = {y for y in order[:j] if rng.random() < prob}
            pred[x] = earlier.union(*(pred[y] for y in earlier))
        colors = frontier_colors(frozenset(order), pred, table.__getitem__)
        check(order, pred, colors, table.__getitem__, rng, totals)
    print('binary and Vamos', dict(totals))

    totals = Counter()
    for _ in range(20):
        # Two unrelated chains of buckets, so their elements can interleave.
        pred = {}
        n = 0
        for _ in range(2):
            earlier = set()
            for b in rng.sample([1, 2, 4, 8, 16, 32], 6):
                for x in range(n, n+b):
                    pred[x] = earlier.copy()
                earlier.update(range(n, n+b))
                n += b
        order, rest = [], set(pred)
        while rest:
            x = rng.choice(sorted(x for x in rest if not pred[x] & rest))
            rest.remove(x)
            order.append(x)
        r = rng.randrange(1, n)
        check(order, pred, dict.fromkeys(order, 0), lambda s: min(r, len(s)), rng, totals)
    print('multiscale uniform', dict(totals))
