"""Check the rank profiles and every hidden flag on binary [I3|A]."""
from itertools import permutations, product

from check_loser_cover import ranks


def sums(values):
    yield 0
    total = 0
    for x in values:
        total += x
        yield total


def check(cols):
    cols = tuple(x for x in cols if x)  # loops are removed first
    r = ranks(cols)
    n, rank = len(cols), r[-1]
    bits = [1 << i for i in range(n)]
    sets = range(1 << n)
    layers = [[s for s in sets if r[s] == i] for i in range(rank+1)]
    largest = [max(map(int.bit_count, layer)) for layer in layers]
    closure = {s: sum(x for x in bits if r[s | x] == r[s]) for s in sets}
    flags = []
    for base in layers[-1]:
        if base.bit_count() != rank:
            continue
        for perm in permutations(x for x in bits if base & x):
            chain = [closure[s] for s in sums(perm)]
            sizes = [(b ^ a).bit_count() for a, b in zip(chain, chain[1:])]
            top = list(sums(sorted(sizes, reverse=True)))
            assert all(a <= b for a, b in zip(largest, top))
            gap = max(m - x.bit_count() for m, x in zip(largest, chain))
            disorder = max(m - x.bit_count() for m, x in zip(top, chain))
            flags.append((gap, chain, base, disorder))
    cost, path, _, _ = min(flags)
    for _, chain, g, disorder in flags:
        assert cost <= disorder
        depth = max(r[x] - (g & x).bit_count() for x in path)
        excess = max(i + max((x & ~g).bit_count() for x in layer) - largest[i]
                     for i, layer in enumerate(layers))
        assert depth <= cost + excess <= cost + disorder
        if disorder == 0:
            for a, b in zip(path, path[1:]):
                assert ((a ^ b) & g).bit_count() == 1
    return len(flags)


def connected(m):
    # Two sizes. Each layer after the first has a column joining consecutive rows.
    for i in range(2*m):
        x = 1 << i
        yield x
        yield x ^ (x >> 1)
        if i < m:
            yield x
            yield x


def bad_ties(m):
    early = [1 << i for i in range(3*m)]
    rows = early + [x ^ y for x, y in zip(early, early[1:])]
    late = [1 << (3*m+j) for j in range(m)]
    mates = [x ^ (7 << (3*j)) for j, x in enumerate(late)]
    # All visible columns in each quotient are distinct nonzero vectors.
    for k in range(m+1):
        mask = sum(late[:k])
        live = [x & ~mask for x in rows + late[k:] + mates]
        assert 0 not in live and len(set(live)) == len(live)
    # Triangular basis of winners, in an order witnessing disorder one.
    winners = early + mates
    sizes = [0] * len(winners)
    for x in rows + late + mates:
        sizes[x.bit_length()-1] += 1
    assert sizes == [1] + [2] * (4*m-1)


if __name__ == '__main__':
    count = sum(check((1, 2, 4) + a) for a in product(range(8), repeat=3))
    print("512 matrices,", count, "ordered bases checked")
    for m in range(1, 5):
        cols = list(connected(m))
        winners = [sum(4 if j < m else 2 for j in range(i)) for i in range(2*m)]
        span = {0}
        sizes = []
        for w in winners:
            old = span
            span = old | {y ^ cols[w] for y in old}
            sizes.append(sum(x in span and x not in old for x in cols))
        assert sizes == [4] * m + [2] * m
        assert all(((x >> 1) ^ x) in cols for x in (1 << i for i in range(1, 2*m)))
    print("Connected examples checked")
    for m in range(1, 33):
        bad_ties(m)
    print("Adversarial parallel-class ties checked")
