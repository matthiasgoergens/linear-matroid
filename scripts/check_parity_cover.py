"""Exhaust all binary port assignments on small random triple systems."""
from collections import Counter
from itertools import product
from random import Random

from check_packet_splice import greedy


def trial(rng, n, density):
    # Labels are in true weight order. Assign colours before filtering.
    rows = {}
    constant = 1 << (6*n)
    for t in product(range(n), repeat=3):
        if rng.random() < density:
            row = constant
            for role, x in enumerate(t):
                row |= 1 << (6*x + 2*role + rng.randrange(2))
            rows[t] = row
    active = [t for t in rows if t[0] >= t[2]]
    basis = greedy(rows, active)
    stats = Counter(instances=1, active=len(active), basis=len(basis),
                    diagonal=sum(x == z for x, y, z in active),
                    assignments=constant)

    # The last coordinate is fixed at one for affine equations.
    full = [rows[t] for t in active]
    reduced = [rows[t] for t in basis]
    for a in range(constant, 2*constant):
        ok = all((a & row).bit_count() % 2 == 0 for row in full)
        assert ok == all((a & row).bit_count() % 2 == 0 for row in reduced)
        if ok:
            used = {x for x in range(n) if (a >> (6*x)) & 63}
            assert all(not used.isdisjoint(t) for t in active)
            stats['feasible'] += 1
    assert stats['feasible'] > 0
    return stats


if __name__ == '__main__':
    rng = Random(20261230)
    counts = Counter()
    for size in range(1, 4):
        for density in (.2, .5, .8, 1., 1., 1.):
            counts.update(trial(rng, size, density))
    assert counts['active'] > counts['basis']
    print(dict(counts))
