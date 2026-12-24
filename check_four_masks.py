"""Check the triangular change of basis over GF(2), including interleaved cells."""
from random import Random


def scan(v, order):
    pivots = {}
    wins, deps = set(), {}
    for i in order:
        a, support = v[i], 0
        while a:
            p = a.bit_length()
            if p not in pivots:
                pivots[p] = a, support ^ (1 << i)
                wins.add(i)
                break
            b, bitset = pivots[p]
            a ^= b
            support ^= bitset
        else:
            deps[i] = support
    return wins, deps


def check(v, cell):
    order = range(len(v))
    lex = sorted(order, key=cell.__getitem__)
    x, _ = scan(v, order)
    y, deps = scan(v, lex)
    w = v.copy()
    changed = False
    # Keeping common winners is harmless for this independence test.
    for i in x - y:
        for j in y:
            if cell[i] == cell[j] and deps[i] >> j & 1:
                assert j < i
                w[i] ^= v[j]
                changed = True
        assert i in scan(w, [j for j in lex if cell[j] < cell[i]] + [i])[1]
    assert scan(w, x)[0] == x
    masks = [[i for i in order if bit in cell[i]] for bit in '1234']
    ranks = [len(scan(v, a)[0]) for a in masks]
    assert ranks == [len(scan(w, a)[0]) for a in masks]
    assert len(x - y) <= sum(ranks) - 2 * len(x)
    return changed


if __name__ == '__main__':
    rng = Random(401)
    changed = 0
    for _ in range(10000):
        size = rng.randrange(6, 41)
        rank = rng.randrange(2, size)
        changed += check([rng.getrandbits(rank) for _ in range(size)],
                         rng.choices('12 13 14 23 24 34'.split(), k=size))
    assert changed
    print('10000 instances passed,', changed, 'with same-cell subtractions')
