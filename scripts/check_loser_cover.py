"""Exhaustive layout and order check for binary [I3 | A], including loops."""
from itertools import permutations, product


def prefixes(order):
    s = 0
    for x in order:
        s |= x
        yield s


bits = [1 << i for i in range(6)]
orders = [(o, tuple(prefixes(o))) for o in permutations(bits)]
size = [s.bit_count() for s in range(64)]


def ranks(cols):
    span = [{0}]
    for x in cols:
        span += [t | {a ^ x for a in t} for t in span]
    return [len(s).bit_length() - 1 for s in span]


def densest_layout(r, k):
    # Scaled by six to represent denominators 1, 2 and 3 exactly.
    bound = [6 * (size[s] + k) // d if d else 1000 for s, d in enumerate(r)]
    return max((min(map(bound.__getitem__, path)) - 6, path) for _, path in orders)


def check(cols):
    r = ranks(cols)
    excess, layout = min((max(2*r[s] - size[s] for s in p), p) for _, p in orders)
    trials = [densest_layout(r, k) for k in range(4)]
    bases = {s for s in range(64) if size[s] == r[s] == 3}
    fields = {}
    for g in bases:
        losers = 63 ^ g
        nullity = 3 - r[losers]
        depth = lambda p: max(r[s] - size[g & s] for s in p)
        assert depth(layout) <= excess + nullity
        for k, (slope, path) in enumerate(trials):
            debt = max(6 * size[losers & s] - slope*r[s] for s in range(64))
            assert 6 * depth(path) <= 6*k + debt
        fields[g] = (nullity, depth(layout))
    for order, path in orders:
        g = sum(x for x, s in zip(order, path) if r[s] > r[s ^ x])
        first = {}
        last = {}
        for y in order:
            if y & g:
                continue
            for x in order:
                if x & g and g ^ x ^ y in bases:
                    first.setdefault(x, y)
                    last[y] = x
        h = sum(first[x] == y for y, x in last.items())
        nullity, d = fields[g]
        assert h <= 3 - nullity and excess <= 4 - h
        assert d <= 7 - 2*h


if __name__ == '__main__':
    for a in product(range(8), repeat=3):
        check((1, 2, 4) + a)
    print("512 binary matrices, 368640 strict orders checked")
