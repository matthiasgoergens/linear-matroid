"""Check both simultaneous extremisers for every nested answer on [I3 | A] and [A | I3]."""
from collections import defaultdict
from itertools import product

from check_loser_cover import bits, orders, prefixes, ranks, size


cuts = tuple(prefixes(bits))
ground = cuts[-1]


def relaxed(order, r):
    h = 0
    for x in order:
        if all(size[(h | x) & a] <= r[a] for a in cuts):
            h |= x
    return h


def extrema(h, r):
    sigma = []
    prev = 0
    for a in cuts:
        if size[h & a] == r[a]:
            layer = a ^ prev
            sigma.extend(x for x in bits if x & layer & h)
            sigma.extend(x for x in bits if x & layer & ~h)
            prev = a
    tau = [x for x in reversed(sigma) if x & h]
    tau.extend(x for x in reversed(sigma) if not x & h)
    return tuple(sigma), tuple(tau)


def check(cols):
    r = ranks(cols)
    groups = defaultdict(dict)
    for order, path in orders:
        g = sum(x for x, a in zip(order, path) if r[a] > r[a ^ x])
        groups[relaxed(order, r)][order] = g
    for h, answers in groups.items():
        sigma, tau = extrema(h, r)
        assert sigma in answers and tau in answers
        bases = set(answers.values())
        for a in (0, *prefixes(sigma)):
            counts = [size[g & a] for g in bases]
            assert size[answers[sigma] & a] == max(counts) == r[a]
            assert size[answers[tau] & a] == min(counts)
            width = r[a] + r[h & ~a] - r[h] + r[ground ^ (a & ~h)] - r[ground]
            assert max(counts) - min(counts) == width <= size[h] - r[h]
    return len(groups)


if __name__ == '__main__':
    # With the identity first, the relaxation is uniform. Putting it last
    # also tests binding intermediate quotas, including zero quotas.
    identity = (1, 2, 4)
    for name, first in (("[I3 | A]", True), ("[A | I3]", False)):
        total = sum(check(identity + a if first else a + identity)
                    for a in product(range(8), repeat=3))
        print(f"{name}: 512 matrices, {512 * len(orders)} orders, {total} nested answers checked")
