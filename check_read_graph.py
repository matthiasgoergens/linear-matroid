"""Check directed requests in the propagated two-completion test.

A rank scan supplies each outside threshold. The last assertion for each
charge decodes the original report using just the inherited raw category.
"""
from bisect import bisect_left
from collections import Counter
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy


def trial(rng, n, rank, limit, counts, rounds=1):
    ids = set(range(n))
    weight = rng.sample(range(10000), n)
    order = sorted(ids, key=weight.__getitem__)
    truth = scan(rank, set(), order)
    # Requests are asymmetric. Only propagation sees their undirected union.
    req = [{i} | set(rng.sample(order, rng.randrange(3))) for i in range(n)]
    if rng.randrange(3) == 0:
        hub = rng.choice(order)
        for i in ids:
            req[i].add(hub)
    anchors = sorted(rng.sample(order, rng.randrange(n//2+1)), key=weight.__getitem__)
    boundaries = [weight[i] for i in anchors]
    points = set(anchors)
    cuts, gaps = {}, {}
    actual = {}
    raw = [{}, {}]
    # (category, side, tie ID or point coordinate, inherited offset).
    # Odd categories are anchors and even categories are elementary gaps.
    for i in ids:
        if i in anchors:
            actual[i] = (2*anchors.index(i)+1, 0, weight[i], 0)
        else:
            gaps[i] = gap = bisect_left(boundaries, weight[i])
            actual[i] = (2*gap, 0, weight[i], 0)
            cuts[i] = ends = [j for j in range(len(anchors)) if rng.randrange(2)]
            idx = bisect_left(ends, gap)
            lo = ([-1]+ends)[idx]+1
            hi = (ends+[len(anchors)])[idx]
            if lo == hi and rng.randrange(3) == 0:
                points.add(i)
            raw[0][i] = (2*lo, -1, i, 0)
            raw[1][i] = (2*hi, 1, i, 0)
        if i in points:
            raw[0][i] = raw[1][i] = actual[i]

    def completion(right):
        src = {}
        for i in order[::-1] if right else order:
            candidates = [i] + [src[j] for j in adj[i] if j in src]
            src[i] = (min if right else max)(candidates, key=raw[right].get)
        groups = [{i for i in ids if src[i] == j} for j in range(n)]
        pos = {}
        for j, group in enumerate(groups):
            pending = set(group)
            while pending:
                if len(group) <= limit:
                    i = (max if right else min)(pending, key=weight.__getitem__)
                else:
                    available = [i for i in pending if not any(
                        (weight[y] > weight[i] if right else weight[y] < weight[i])
                        for y in pending & (adj[i]-{i}))]
                    i = min(available)
                offset = len(group)-len(pending)
                assert (i == j) == (offset == 0)
                pos[i] = (*raw[right][j][:3], -offset if right else offset)
                pending.remove(i)
        return pos, src, groups

    def test_round():
        requests = set()
        sides = [completion(right) for right in (0, 1)]
        for i in ids:
            assert sides[0][0][i] <= actual[i] <= sides[1][0][i]
        decisions = []
        charges = 0
        for right, (pos, src, groups) in enumerate(sides):
            alt = sides[1-right][0]
            seq = sorted(ids, key=pos.get)
            basis = scan(rank, set(), seq)
            decided = set()
            for i in ids:
                counts['tests'] += 1
                local = req[i] | {y for y in ids if src[y] in req[i]
                                  and len(groups[src[y]]) <= limit}
                fixed = {y for y in local if pos[y] < pos[i]}
                outside = [y for y in seq if y not in local]
                pred = fixed | {y for y in outside if pos[y] < alt[i]}
                earlier = set(order[:order.index(i)])
                assert pred <= earlier if right else earlier <= pred
                bit = rank(pred | {i}) > rank(pred)
                if bit != right:
                    decided.add(i)
                if bit == (i in basis):
                    continue
                charges += 1
                assert i not in points and bit == right
                before = scan(rank, fixed, outside)
                after = scan(rank, fixed | {i}, outside)
                assert after <= before and len(before-after) == 1
                y, = before-after
                j = src[y]
                if len(groups[j]) > limit:
                    counts['large'] += 1
                else:
                    assert j not in req[i]
                    requests.add((i, j))
                counts['inherited'] += int(j != y)
                cat = raw[right][j][0]
                if j in anchors and j != y:
                    counts['anchor follower'] += 1
                    cat += -1 if right else 1
                edges = [2*z+1 for z in cuts[i]]
                assert cat not in edges
                assert bisect_left(edges, cat) == bisect_left(edges, 2*gaps[i])
            assert decided <= (ids-truth if right else truth)
            decisions.append(decided)
        assert charges == n-sum(map(len, decisions))
        counts['charges'] += charges
        return decisions, requests, charges

    # All rounds use the same minor and raw slots, including for labels
    # decided earlier. Only after both orientations do new requests take effect.
    if rounds > 1:
        req = [{i} for i in ids]
    initial_size = list(map(len, req))
    survivors = ids.copy()
    wins, losses, seen = set(), set(), set()
    for step in range(rounds):
        adj = [req[i] | {j for j in ids if i in req[j]} for i in range(n)]
        (left, right), requests, charges = test_round()
        assert not requests & seen and len(requests) <= charges
        seen.update(requests)
        previous = len(survivors)
        survivors &= ids - left - right
        wins.update(left)
        losses.update(right)
        assert wins <= truth and losses <= ids - truth
        assert survivors == ids - wins - losses and len(survivors) <= charges
        if step:
            counts['additional decisions'] += previous - len(survivors)
            counts['later requests'] += len(requests)
        for i, j in requests:
            req[i].add(j)
        assert all(len(req[i]) <= initial_size[i] + 2*(step+1) for i in ids)


if __name__ == '__main__':
    rng = Random(143543)
    stats = Counter()
    for _ in range(5000):
        n = rng.randrange(5, 13)
        cols = rng.choices(range(1 << (n//2)), k=n)
        trial(rng, n, lambda s: len(greedy(cols, (), s)), rng.randrange(1, 5), stats)
        trial(rng, 8, vamos, rng.randrange(1, 5), stats)
    print(dict(stats))
    adaptive = Counter()
    for _ in range(1000):
        n = rng.randrange(8, 17)
        cols = rng.choices(range(1 << (n//2)), k=n)
        trial(rng, n, lambda s: len(greedy(cols, (), s)), rng.randrange(1, 5), adaptive, 5)
        trial(rng, 8, vamos, rng.randrange(1, 5), adaptive, 5)
    assert adaptive['additional decisions'] and adaptive['later requests']
    print('Adaptive rounds', dict(adaptive))
