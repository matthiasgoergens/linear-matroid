"""Check cuts and cell-greedy references in padded binary pair examples.

The checks use the whole order. They test the construction and exchange
claims, not the probability of expansion or a comparison budget.
"""
from random import Random

from check_boundary import greedy


def padded(t, k, rng):
    # Row IDs 0,...,k-1 are cheap padding. The old t rows come next,
    # followed by t old outsiders and finally the costly padding.
    r = k + t
    rows = [1 << i for i in range(r)]
    outsiders = [(1 << (k+i)) | rng.getrandbits(k+i) for i in range(t)]
    return rows + outsiders + [rng.getrandbits(r) for _ in range(k)]


def cuts(cols):
    r = len(cols)//2
    rows = set(range(r))
    outsiders = set(range(r, 2*r))

    def cross(a, x):
        mask = sum(1 << i for i in a)
        vectors = [cols[j] & mask for j in x]
        return len(greedy(vectors, (), range(len(vectors))))

    for bits in range(1 << (2*r)):
        u = {i for i in range(2*r) if bits >> i & 1}
        v = (rows | outsiders) - u
        lam = len(greedy(cols, (), u)) + len(greedy(cols, (), v)) - r
        assert lam == cross(u & rows, v & outsiders) + cross(v & rows, u & outsiders)
    return 1 << (2*r)


def cells(cols, k, rng, exhaustive):
    n = len(cols)
    r = n//2
    pairs = list(zip(range(k, r), range(r, n-k)))
    order = list(range(k)) + [e for b, x in pairs for e in (x, b)] + list(range(n-k, n))
    assert greedy(cols, (), order) == set(range(k)) | set(range(r, n-k))
    pos = {x: i for i, x in enumerate(order)}
    if exhaustive:
        masks = range(1 << (n-1))
    else:
        masks = [sum(1 << (j*n//c - 1) for j in range(1, c))
                 for c in (1, 2, 4, 8, 16, 32, 64)]
        masks += [rng.getrandbits(n-1) for _ in range(8)]
    for mask in masks:
        cell = {}
        c = 0
        for i, e in enumerate(order):
            cell[e] = c
            c += (mask >> i) & 1
        basis = greedy(cols, (), sorted(range(n), key=cell.get))
        same = [(b, x) for b, x in pairs if cell[x] == cell[b]]
        assert basis == set(range(k)) | {b if cell[x] == cell[b] else x for b, x in pairs}
        assert len(same) >= len(pairs) - c
        for b, x in same:
            assert pos[x] < pos[b] and greedy(cols, basis-{b}, [x]) == {x}
        if exhaustive:
            improving = {(b, x) for b in basis for x in set(order)-basis
                         if pos[x] < pos[b] and greedy(cols, basis-{b}, [x])}
            assert improving == set(same)
    return len(masks)


def test():
    rng = Random(913400)
    cut_count = cell_count = 0
    for t, k in ((1, 1), (2, 1), (2, 2), (3, 2), (4, 2)):
        for _ in range(5):
            cols = padded(t, k, rng)
            cut_count += cuts(cols)
            cell_count += cells(cols, k, rng, True)
    print(f'{cut_count} cuts and {cell_count} contiguous partitions passed on 25 small cases')
    total = sum(cells(padded(t, k, rng), k, rng, False)
                for t, k in ((128, 64), (256, 32), (512, 64)))
    print(f'{total} sampled partitions passed on 3 larger cases')


if __name__ == '__main__':
    test()
