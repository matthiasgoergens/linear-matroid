"""Sparse annihilator layers versus projected binary greedy winners.

Rows are bits. The identity columns come last and are never suspended.
"""
from collections import Counter
from itertools import product
from random import Random

from check_boundary import greedy


def check(r, levels, t, suspended):
    columns = []
    groups = []
    for layer in levels:
        groups.append(range(len(columns), len(columns)+len(layer)))
        columns.extend(layer)
    m = len(columns)
    columns.extend(1 << i for i in range(r))
    live = [x for x in range(m+r) if not (suspended >> x & 1)]
    sparse = [v for v in range(1, 1 << r) if v.bit_count() <= t]
    stats = Counter(cases=1, projections=len(sparse))
    R = []
    for group in groups:
        support = 0
        for v in sparse:
            if all((v & columns[x]).bit_count() % 2 == 0 for x in group if x in live):
                support |= v
        R.append(support)
        for x in group:
            if (support & columns[x]).bit_count() == 1:
                assert suspended >> x & 1
                stats['single touches'] += 1

    union = set()
    for rows in sparse:
        winners = greedy([v & rows for v in columns], (), live)
        assert len(winners) == rows.bit_count()
        union.update(winners)
    bound = len(groups[0])
    for support, group in zip(R, groups[1:]):
        layer_winners = union.intersection(group)
        assert all(columns[x] & support for x in layer_winners)
        degree = sum((columns[x] & support).bit_count() for x in group)
        assert len(layer_winners) <= min(len(group), degree)
        bound += min(len(group), degree)
        stats['later winners'] += len(layer_winners)
    identity = {x for x in union if x >= m}
    assert all(columns[x] & R[-1] for x in identity)
    stats['identity winners'] += len(identity)
    bound += R[-1].bit_count()
    assert len(union) <= bound
    stats['tight'] += len(union) == bound
    stats['beats live count'] += bound < len(live)
    return stats


if __name__ == '__main__':
    total = Counter()
    # Every ordered binary 3x3 matrix, every split into two or three
    # nonempty consecutive layers, every suspension and every positive t.
    for cols in product(range(8), repeat=3):
        for layers in ((cols[:1], cols[1:]), (cols[:2], cols[2:]),
                       (cols[:1], cols[1:2], cols[2:])):
            for t in range(1, 4):
                for H in range(8):
                    total.update(check(3, layers, t, H))
    print('Exhaustive:', dict(total))
    rng = Random(741)
    for _ in range(500):
        r = rng.randint(4, 7)
        layers = [[rng.getrandbits(r) for _ in range(rng.randint(1, 5))]
                  for _ in range(rng.randint(2, 5))]
        total.update(check(r, layers, rng.randint(1, r), rng.getrandbits(sum(map(len, layers)))))
    assert total['single touches'] and total['later winners'] and total['beats live count']
    print('Total:', dict(total))
