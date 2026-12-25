"""Check hidden anchor stages and count decoding on binary matroids.

The verifier uses exact orders to inspect all hidden proxy bases.
Only the final sample and counts are needed by the algorithm.
"""
from collections import Counter
from itertools import permutations, product
from random import Random

from check_packet_splice import distance, greedy
from check_batch_updates import binary_bases


def trial(rng, n, h=2):
    labels = list(range(n))
    cols = [rng.randrange(1 << (n//2)) for _ in labels]
    bases = binary_bases(cols)
    pred = []
    for x in labels:
        parents = {y for y in range(x) if rng.random() < .32}
        pred.append({x}.union(*(pred[y] for y in parents)))
    packets = [set(labels)]
    if rng.randrange(2):
        a = set(rng.sample(labels, rng.randrange(1, n)))
        packets = [a, set(labels)-a]
    legal = {}
    for order in permutations(labels):
        if any(order.index(y) > order.index(x) for x in labels for y in pred[x]):
            continue
        high = greedy(cols, order)
        legal[order] = sum(distance(order, high, a) for a in packets)
    e = max(legal.values())
    stats = Counter(instances=1)
    for order in rng.sample(list(legal), min(20, len(legal))):
        stats['orders'] += 1
        w = {x: j+1 for j, x in enumerate(order)}
        rows = [[x for x in order if x in a] for a in packets]
        prefix = {x: set(row[:i+1]) for row in rows for i, x in enumerate(row)}
        pool = {x: set().union(*(prefix[z] for z in pred[x])) for x in labels}
        sample = set(labels)
        fine = w
        actual = previous = greedy(cols, order)
        loss = 0
        for _ in range(h):
            old = sample
            sample = {x for x in sample if rng.randrange(2)}
            coarse = {x: max((w[z] for z in pool[x] & sample), default=0) for x in labels}
            proxy = tuple(sorted(labels, key=lambda x: (coarse[x], x)))
            assert proxy in legal
            current = greedy(cols, proxy)
            edges, fee = [], 0
            for row in rows:
                cuts = [0]+[i for i, x in enumerate(row) if x in sample]+[len(row)]
                gap = max(b-a for a, b in zip(cuts, cuts[1:]))
                fee += gap
                edges.extend((x, y) for x, y in zip(row, row[gap:]) if y in current)
            assert all(fine[x] < coarse[y] for x, y in edges)
            errors = [(x, y) for x, y in edges if x not in previous]
            assert sum(max(0, len(current & a)-len(previous & a)) for a in packets) <= fee+len(errors)
            loss += fee+len(errors)
            stats['errors'] += len(errors)
            for x, y in errors:
                blockers = {fine[z] for z in pred[y] if fine[z] > coarse[y]}
                assert blockers <= {w[z] for z in pool[y] & (old-sample)}
            redkeys = sorted({fine[x] for x, y in errors})
            for mask in product((False, True), repeat=len(redkeys)):
                red = {key for key, bit in zip(redkeys, mask) if bit}
                chosen = [(x, y) for x, y in errors if fine[x] in red and
                          all(fine[z] not in red or fine[z] <= coarse[y] for z in pred[y])]
                if not chosen:
                    continue
                times = {z: max([coarse[z]]+[fine[x] for x, y in chosen if x in pred[z]])
                         for z in labels}
                u = tuple(sorted(labels, key=lambda z: (times[z], z)))
                res = greedy(cols, u)
                assert all(x not in res and y in res and u.index(x) < u.index(y)
                           for x, y in chosen)
                assert len(chosen) <= legal[u] <= e
                stats['witnesses'] += 1
            fine, previous = coarse, current
        def counts(a):
            return Counter(fine[x] for x in a)
        target = counts(previous)
        candidates = [a for a in bases if counts(a) == target]
        decoded = min(candidates, key=sum)
        assert decoded == previous
        output = {x for row in rows for x in row[:len(decoded.intersection(row))]}
        assert len(actual-output) <= loss+e
    return stats


if __name__ == '__main__':
    rng = Random(4147)
    total = Counter()
    for _ in range(300):
        total.update(trial(rng, rng.randint(4, 7)))
    assert total['errors'] and total['witnesses']
    print(dict(total))
