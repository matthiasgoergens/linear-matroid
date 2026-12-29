"""Audit simultaneous cover predictions on every mask of sorted columns.

Bit i denotes the (i+1)st cheapest column. A row slot counts cheaper
columns. The probe uses the slot only to answer threshold comparisons.
"""
from itertools import product
from random import Random


def probe(weights, neighbors, slot, columns, K, B):
    W = sum(weights)
    buckets = [[] for _ in range(columns + 1)]
    for mask in range(len(weights)):
        available = neighbors & ~mask
        if available:
            buckets[(available & -available).bit_length()].append(mask)

    pending = []
    mass = yes = 0
    lo, hi = 0, columns + 1
    for index, tied in enumerate(buckets):
        mass += sum(weights[i] for i in tied)
        if K * mass < W:
            pending.extend(tied)
            continue
        if index > slot:
            hi = index
            break
        lo = index
        yes += 1
        pending.extend(tied)
        for i in pending:
            assert weights[i] % 2 == 0
            weights[i] //= 2
        pending = []
        mass = 0
    for i in pending:
        weights[i] *= B
    assert lo <= slot < hi
    assert 2*K*sum(weights) + yes*W <= (2*K + 2*B)*W
    return lo, hi, yes


def audit(columns, rows, a):
    m = len(rows)
    h = columns + 1
    B = 1 << a
    K = (B*m + h - 1) // h
    # Scale every initial unit by 2^m to permit exact integer halving.
    weights = [1 << m] * (1 << columns)
    yes = 0
    transcript = []
    for neighbors, slot in rows:
        lo, hi, count = probe(weights, neighbors, slot, columns, K, B)
        yes += count
        transcript.append((neighbors, lo, slot, hi - 1))
    assert yes <= 2*K*(h + 1) + 4*B*m
    assert weights[-1] == 1 << m  # The full mask always forecasts blanks.

    worst = 0
    for mask, weight in enumerate(weights):
        def hits(index):
            return sum(bool(row[0] & ~mask & ((1 << row[index]) - 1))
                       for row in transcript)

        certain, actual, reported = map(hits, (1, 2, 3))
        assert certain <= actual <= reported
        unresolved = reported - certain
        assert weight == 1 << (m - certain + a*unresolved)
        assert a*unresolved <= 3*h + 1 + certain
        worst = max(worst, reported - actual)
    return yes, worst


if __name__ == '__main__':
    results = []
    for c in range(3):
        possible = list(product(range(1 << c), range(c + 1)))
        for m in range(3):
            for rows in product(possible, repeat=m):
                for a in (1, 2, 4):
                    results.append(audit(c, rows, a))
    rng = Random(419)
    for _ in range(500):
        c = rng.randint(1, 9)
        rows = [(rng.randrange(1 << c), rng.randrange(c + 1))
                for _ in range(rng.randint(1, 35))]
        results.append(audit(c, rows, rng.randint(1, 6)))
    yes, extras = map(sum, zip(*results))
    assert yes and extras
    print(f"{len(results)} trials passed, {yes} positive probes, "
          f"{extras} extra rows summed over worst masks.")
