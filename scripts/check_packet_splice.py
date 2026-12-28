"""Exhaustive extension checks on small binary quotient pairs.

Sorting inside packets is for verification. Only chunk boundaries
and the order of chunk maxima are needed by the prediction procedure.
"""
from itertools import permutations
from collections import Counter
from random import Random


def greedy(cols, order):
    out, pivots = set(), {}
    for x in order:
        v = cols[x]
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                out.add(x)
                break
            v ^= pivots[i]
    return out


def distance(order, winners, packet):
    word = [x in winners for x in order if x in packet]
    return min(word[:j].count(False) + word[j:].count(True)
               for j in range(len(word)+1))


def trial(rng, n):
    labels = list(range(n))
    dim = rng.randint(1, n)
    cols = [rng.randrange(1 << dim) for _ in labels]
    # The lower matroid forgets one coordinate.
    lower = [v >> 1 for v in cols]
    pred = []
    for x in labels:
        parents = {y for y in range(x) if rng.random() < .35}
        pred.append(parents.union(*(pred[y] for y in parents)))
    packets = [set(labels)]
    if rng.randrange(2):
        a = set(rng.sample(labels, rng.randrange(1, n)))
        packets = [a, set(labels)-a]
    legal = {}
    e = 0
    guarded = True
    for order in permutations(labels):
        if any(order.index(y) > order.index(x) for x in labels for y in pred[x]):
            continue
        high, low = greedy(cols, order), greedy(lower, order)
        assert low <= high
        legal[order] = high, low
        e = max(e, sum(distance(order, high, a) for a in packets))
        for a in packets:
            guarded &= all(order.index(x) > order.index(y)
                           for x in a-high for y in low & a)

    stats = Counter(instances=1)
    for order, (high, low) in legal.items():
        stats['extensions'] += 1
        w = {x: 2*j+2 for j, x in enumerate(order)}
        release = dict.fromkeys(order, 0)
        chunks = []
        fee = 0
        for a in packets:
            u = [x for x in order if x in a]
            size = rng.randint(1, min(3, len(u)))
            fee += size
            for i in range(size, len(u), size):
                group = u[i:i+size]
                chunks.append((sorted(u[i-size:i]), group))
                for y in group:
                    release[y] = w[u[i-1]]+1
        t = {x: max(release[z] for z in pred[x] | {x}) for x in labels}
        proxy = tuple(sorted(labels, key=lambda x: (t[x], x)))
        upper, bottom = legal[proxy]
        def transfers(basis):
            return [(x, y) for earlier, later in chunks
                    for x, y in zip(earlier, sorted(basis.intersection(later)))]

        if guarded:
            stats['guarded'] += 1
            C = {x for x, y in transfers(bottom)}
            assert C <= high and len(C)+fee >= len(low)
        edges = transfers(upper)
        colours = []
        for x, y in edges:
            for group in colours:
                if all(x not in pred[v] | {v} and z not in pred[y] | {y}
                       for z, v in group):
                    break
            else:
                group = []
                colours.append(group)
            group.append((x, y))
        wrong = 0
        for group in colours:
            targets = {x for x, y in group}
            s = {z: max([t[z]]+[w[x] for x in targets if x == z or x in pred[z]])
                 for z in labels}
            merged = tuple(sorted(labels, key=lambda z: (s[z], z)))
            res, _ = legal[merged]
            for x, y in group:
                assert merged.index(x) < merged.index(y) and y in res
                if x not in high:
                    assert x not in res
            bad = len(targets-high)
            stats['multiple errors'] += bad > 1
            assert bad <= sum(distance(merged, res, a) for a in packets) <= e
            wrong += bad
        assert len(high) - (len(edges) - wrong) <= fee + len(colours)*e
    return stats


if __name__ == '__main__':
    rng = Random(4146)
    total = Counter()
    for _ in range(240):
        total.update(trial(rng, rng.randint(4, 7)))
    assert total['multiple errors'] and total['guarded']
    print(dict(total))
