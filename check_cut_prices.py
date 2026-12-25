"""Exhaust integer price lines including ties for small promotion cubes."""
from itertools import product
from math import isqrt
from check_range_cube import greedy


def verify(columns, d, cuts):
    # The first d labels form the old basis. The last d form the new one.
    m = len(cuts)
    n = 4*d
    radius = 3*n*(1+isqrt(m-1))
    switches = range(d, 2*d)
    signs = [tuple(1 if a >> x & 1 else -1 for a in cuts) for x in switches]
    answers = {}
    for s in product((False, True), repeat=d):
        order = sorted(range(2*d), key=lambda i: not (i >= d and s[i-d]))
        answers[s] = greedy(order, columns)
    for s, g in answers.items():
        assert g >> d == sum(bit << i for i, bit in enumerate(s))
        for i in range(d):
            diff = g ^ answers[s[:i] + (not s[i],) + s[i+1:]]
            assert diff.bit_count() == 2
            assert any((diff & a).bit_count() == 1 for a in cuts)
    prices = range(-n, n+1)
    widths = []
    for a in cuts:
        counts = [(g & a).bit_count() for g in answers.values()]
        widths.append(max(counts)-min(counts))
    assert d*d <= m * sum(widths)**2
    good = [0]*d
    collisions = paid = 0
    for z in product(prices, repeat=m):
        scores = [i+1+sum(x*y for x,y in zip(row,z)) for i,row in enumerate(signs)]
        for t in set(scores):
            if abs(t) > radius:
                continue
            changes = 0
            for j, a in enumerate(cuts):
                def read(k):
                    state = tuple(2*(v-t)+k*signs[i][j] > 0 for i,v in enumerate(scores))
                    return (answers[state] & a).bit_count()
                change = read(1)-read(-1)
                assert change >= 0
                changes += change
            paid += changes
            if scores.count(t) == 1:
                good[scores.index(t)] += 1
                assert changes >= 1
            else:
                collisions += 1
    assert min(good)*2 >= len(prices)**m
    assert sum(good) <= paid <= (2*radius+1)*sum(widths)*len(prices)**(m-1)
    print('dimension', d, 'axes', m, 'ties', collisions, 'good', good, 'paid', paid)
    return collisions


if __name__ == '__main__':
    # Parallel pairs and a triangular binary matrix with context-dependent swaps.
    assert verify([1,2,4,8]*2, 4, [0b11000011, 0b10100101]) > 0
    assert verify([1,2,4,3,6,4], 3, [0b000111, 0b001010]) > 0
