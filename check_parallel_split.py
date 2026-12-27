"""Exhaustive labelled four-element checks of PARALLEL_SPLIT.md."""
from check_tight_lift import E, bits, matroids, orders, sets


def scan(r, order, allowed=E, contracted=0):
    chosen = contracted
    for x in order:
        if x & allowed and r[chosen | x] > r[chosen]:
            chosen |= x
    return chosen ^ contracted


def conflicts(j, n):
    return {(b, x) for b in bits for x in bits if b != x
            for s in sets if not s & (b | x)
            and j[s | b] == j[s | x] == j[s | b | x] == j[s]+1
            and n[s | b] == n[s] < n[s | x]}


def matching(edges):
    if not edges:
        return 0
    return max(1 + matching([(c, y) for c, y in edges if b != c and x != y])
               for b, x in edges)


def check(j, n):
    bad = conflicts(j, n)
    worst = extra = missing = 0
    for order in orders:
        g, y = scan(j, order), scan(n, order)
        h = scan(j, order, y) | scan(j, order, E ^ y, y)
        d = j[y] - (g & y).bit_count()
        assert 2*d == (g ^ h).bit_count()
        edges = [(b, x) for b, x in bad if not b & y and x & y
                 and order.index(b) < order.index(x)]
        assert d <= matching(edges)
        worst = max(worst, d)
        extra = max(extra, (y & ~g).bit_count())
        missing = max(missing, (g & ~y).bit_count())
    assert bool(worst) == bool(bad)
    if not bad:
        assert extra == max(n[s]-j[s] for s in sets)
        assert missing == extra + j[E] - n[E]


def extension(r, rules):
    ideals = [s for s in sets if all(not s & b or s & a == a for a, b in rules)]
    return tuple(min(r[i] + (s & ~i).bit_count() for i in ideals) for s in sets)


if __name__ == '__main__':
    ranks = [tuple(max((s & b).bit_count() for b in bases) for s in sets)
             for bases in matroids()]
    assert len(set(ranks)) == 68
    for j in ranks:
        for n in ranks:
            check(j, n)
        for a in sets:
            for b in sets:
                n = extension(j, [(a, b)])
                assert not conflicts(j, n)
                assert all(n[s] == min(j[s | a], j[s & ~b] + (s & b).bit_count())
                           for s in sets)
    a, b, x, z = bits
    j = tuple(int(bool(s & a)) + int(bool(s & (b | x))) for s in sets)
    n = extension(j, [(a, b), (x, z)])
    order = (z, x, b, a)
    assert scan(j, order) == x | a and scan(n, order) == z | b
    assert (x, b) in conflicts(j, n)
    print('Passed 4624 ordered matroid pairs x 24 orders, 17408 rectangles, two-guess example')
