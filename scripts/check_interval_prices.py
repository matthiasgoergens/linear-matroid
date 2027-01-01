"""Check prices shared by tight sets in an interval [I,J].

The bit with the smallest index is cheapest. All labelled matroids on four
elements are tested, so relabelling covers all their orders. The larger
examples use explicit orders. The counts include multiplicity over tight F.
"""
from collections import Counter

from check_layer_walk import bits, families, subsets


def check(rank):
    full = len(rank) - 1

    def greedy(i, j):
        w = 0
        for x in bits(j & ~i):
            if rank[i | w | x] > rank[i | w]:
                w |= x
        return w

    g = greedy(0, full)
    exchange = {y: [b for b in bits(g) if rank[(g ^ b) | y] == rank[full]]
                for y in bits(full ^ g)}
    counts = Counter(matroids=1)
    for j in subsets(full):
        for i in subsets(j):
            w = greedy(i, j)
            paid = g & j & ~w
            for extra in subsets(j & ~i):
                f = i | extra
                if (g & f).bit_count() != rank[f]:
                    continue
                counts['tight triples'] += 1
                assert not paid & ~f and paid.bit_count() == rank[i], (i, f, j, w, g)
                for y in bits(f & ~g):
                    # For a power of two y, mask < y means all members are cheaper.
                    if (g & f) < y:
                        counts['covered losers'] += 1
                        assert not y & w, (i, f, j, w, g, y)
                    if y & w:
                        continue
                    for b in exchange[y]:
                        if b <= paid:
                            continue
                        counts['late exchanges'] += 1
                        assert b & w and not y & i, (i, f, j, w, g, b, y)
                        assert rank[i | (w ^ b) | y] == rank[j], (i, f, j, w, g, b, y)
                        if paid & ~i:
                            counts['late with paid outside I'] += 1
    return counts


def binary_rank(columns):
    values = []
    for mask in range(1 << len(columns)):
        span = {0}
        for x in bits(mask):
            v = columns[x.bit_length() - 1]
            span |= {a ^ v for a in span}
        values.append(len(span).bit_length() - 1)
    return values


if __name__ == '__main__':
    small = Counter()
    for bases in families(4):
        small.update(check([max((z & b).bit_count() for b in bases) for z in range(16)]))
    print('Four labels', dict(small))
    print('Fano', dict(check(binary_rank([1, 2, 4, 3, 5, 6, 7]))))
    print('Binary with parallel copies', dict(check(binary_rank([1, 2, 1, 4, 6, 2, 5, 7, 3]))))
    # Vámos with the four pairs interleaved in price order.
    pairs = [17, 34, 68, 136]
    holes = {a | b for a in pairs for b in pairs if a < b} - {68 | 136}
    print('Vámos', dict(check([min(4, z.bit_count()) - (z in holes) for z in range(256)])))
