"""Exhaust fair thinnings of a fixed fine sample on small binary matroids.

Actual costs are the label indices. Packet strides are fixed before thinning.
"""
from collections import Counter, defaultdict
from itertools import combinations
from random import Random
from check_packet_splice import greedy


def cover(rows, time, winners):
    """Fewest deletions eliminating strict loser-before-winner inversions.

    A surviving loser can tie the last surviving winner. Try each possible
    separating time, including the option of deleting every winner.
    """
    return sum(min(sum((x in winners and time[x] > cut) or
                       (x not in winners and time[x] < cut) for x in row)
                   for cut in [-1] + [time[x] for x in row]) for row, _ in rows)


def trial(rng, n):
    labels = range(n)
    dim = rng.randint(1, n)
    cols = [rng.getrandbits(dim) for _ in labels]
    ids = rng.sample(labels, n)
    pred = []
    for x in labels:
        parents = {y for y in range(x) if ids[y] < ids[x] and rng.random() < .45}
        pred.append({x}.union(*(pred[y] for y in parents)))
    packets = defaultdict(list)
    p = rng.randint(1, 3)
    for x in labels:
        packets[rng.randrange(p)].append(x)
    rows = [(row, rng.randint(1, max(1, len(row)//2))) for row in packets.values()]
    F = frozenset(x for x in labels if rng.randrange(4))
    return check(cols, ids, pred, rows, F)


def check(cols, ids, pred, rows, F):
    labels = range(len(cols))
    prefix = {x: set(row[:i+1]) for row, _ in rows for i, x in enumerate(row)}
    pool = [set().union(*(prefix[y] for y in pred[x])) for x in labels]

    def proxy(C):
        time = [max(U & C, default=-1) for U in pool]
        order = sorted(labels, key=lambda x: (time[x], ids[x]))
        return time, greedy(cols, order)

    outcomes = {frozenset(c): proxy(frozenset(c))
                for r in range(len(F)+1) for c in combinations(F, r)}
    f, fine = outcomes[F]
    charges = defaultdict(Counter)
    stats = Counter(instances=1, subsets=len(outcomes))
    for C, (t, coarse) in outcomes.items():
        for row, d in rows:
            bad = gaps = 0
            for i, y in enumerate(row[d:]):
                x = row[i]
                missing = C.isdisjoint(row[i+1:i+d+1])
                gaps += missing
                assert missing or f[x] < t[y]
                if f[x] < t[y] and x not in fine and y in coarse:
                    bad += 1
                    forced = C if f[x] < 0 else C | {f[x]}
                    s, winners = outcomes[forced]
                    assert s[x] == f[x] < t[y] == s[y]
                    assert x not in winners and y in winners
                    charges[forced][x, y] += 1
                    stats['changed subset'] += forced != C
                    stats['flipped loser'] += x in coarse
            gain = len(coarse.intersection(row)) - len(fine.intersection(row))
            assert max(gain, 0) <= d + gaps + bad
            stats['bad pairs'] += bad
    for C, (t, coarse) in outcomes.items():
        pairs = charges[C]
        endpoints = [z for pair in pairs for z in pair]
        assert len(endpoints) == len(set(endpoints))
        assert all(m <= 2 for m in pairs.values())
        cost = cover(rows, t, coarse)
        assert len(pairs) <= cost
        stats['double charges'] += sum(m == 2 for m in pairs.values())
        stats['deletions'] += cost
    assert stats['bad pairs'] <= 2*stats['deletions']
    stats['factor one fails'] += stats['bad pairs'] > stats['deletions']
    return stats


def interleaved():
    # Integer masses with denominator D^(2i). Check both extreme tie orders.
    for D in (2, 3, 4):
        i = 2*D
        mass = [0, 0]
        collision = 0
        for mask in range(1 << (2*i)):
            weight = (D-1)**(2*i-mask.bit_count())
            a = max([0]+[k+1 for k in range(i) if mask >> (2*k) & 1])
            b = max([0]+[k+1 for k in range(i) if mask >> (2*k+1) & 1])
            collision += weight*(a == b)
            mass[0] += weight*(a > b)
            mass[1] += weight*(a > b or a == b == 0)
        den = D**(2*i)
        zero = (D-1)**(2*i)
        assert (collision-zero)*(2*D-1) == den-zero
        assert 2*mass[0] == den-collision
        assert 4*min(mass) > den


if __name__ == '__main__':
    interleaved()
    # Parallel 0 and 1, coloop 2. Pair (1,2) is bad whenever 2 survives,
    # but a strict proxy inversion requires both 1 and 2 to survive.
    sharp = check([3, 3, 2], [2, 1, 0], [{0}, {1}, {2}],
                  [([0], 1), ([1, 2], 1)], frozenset(range(3)))
    assert sharp['bad pairs'] == 4 and sharp['deletions'] == 2
    sharp = check([3, 3, 2], [2, 1, 0], [{0}, {1}, {2}],
                  [([0], 1), ([1, 2], 1)], frozenset(range(3)))
    assert sharp['bad pairs'] == 4 and sharp['deletions'] == 2
    rng = Random(9412)
    total = Counter()
    for _ in range(500):
        total.update(trial(rng, rng.randint(4, 9)))
    assert total['double charges'] and total['flipped loser']
    print(dict(total))
