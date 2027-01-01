"""Exhaust orders for small column partitions, including the Vamos matroid."""
from itertools import permutations
from random import Random


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def binary(cols):
    def rank(x):
        pivots = {}
        for bit in bits(x):
            v = cols[bit.bit_length() - 1]
            while v:
                if v.bit_length() not in pivots:
                    pivots[v.bit_length()] = v
                    break
                v ^= pivots[v.bit_length()]
        return len(pivots)
    return [rank(x) for x in range(1 << len(cols))]


def check(r, b, groups):
    e = len(r) - 1
    assert r[b] == r[e] == b.bit_count()
    assert sum(groups) == e and all(g & h == 0 for g, h in permutations(groups, 2))
    proxy = [min(z.bit_count() + sum(r[z | (x & g)] - r[z] for g in groups)
                 for z in range(b + 1) if not z & ~b) for x in range(e + 1)]
    assert all(i <= j for i, j in zip(r, proxy))
    assert r[e] == proxy[e]

    def greedy(rank, order, w=0):
        taken = 0
        for x in order:
            if rank[w | x] > rank[w]:
                taken |= x
                w |= x
        return taken

    def needs(y, row):
        return sum(i for i in bits(y) if proxy[(y ^ i) | row] == proxy[y])

    def certify(y, w):
        for x in bits(e ^ y):
            u = w | needs(y, x)
            assert r[u] == r[u | x]

    def extend(w, u, rows):
        return w | greedy(r, bits(rows), u | w)

    data, worst = {}, {}
    for order in permutations(bits(e)):
        y = greedy(proxy, order)
        if y not in data:
            ds = {row: needs(y, row) for row in bits(b & ~y)}
            w = 0
            for d in sorted(set(ds.values()), key=int.bit_count):
                w = extend(w, d, sum(row for row in ds if ds[row] == d))
            certify(y, w)
            data[y] = ds, w
        ds, w = data[y]
        g = greedy(r, order)
        assert not greedy(r, (a for a in order if a & y), w) & ~g
        events = {}
        for row, d in ds.items():
            last = next(a for a in reversed(order) if a & d)
            events[last] = events.get(last, 0) | row
        key = y, tuple((a, events[a]) for a in order if a in events)
        worst[key] = max(worst.get(key, 0), (g & ~y).bit_count())

    strict = 0
    for (y, events), k in worst.items():
        ds, old = data[y]
        a = w = 0
        for _, rows in events:
            for row in bits(rows):
                a |= ds[row]
            w = extend(w, a, rows)
        assert k == w.bit_count() <= old.bit_count()
        strict += k < old.bit_count()
    return len(worst), strict


if __name__ == '__main__':
    rng = Random(903)
    # Four pairs. Five of the six pair unions are circuit-hyperplanes.
    v = [min(4, x.bit_count()) - int(x in (15, 51, 195, 60, 204)) for x in range(256)]
    cases = [(v, 85, [85, 10, 160]), (v, 85, [85, 2, 8, 32, 128])]
    cases.append((binary([1, 2, 4, 8, 3, 3, 12, 13]), 15, [15, 16, 32, 64, 128]))
    for _ in range(80):
        r = binary([1, 2, 4] + [rng.randrange(1, 8) for _ in range(4)])
        groups = rng.choice([[7, 8, 16, 32, 64], [7, 24, 96], [7, 56, 64]])
        cases.append((r, 7, groups))
    results = [check(*case) for case in cases]
    print(len(results), 'presentations,', sum(x for x, _ in results),
          'records,', sum(y for _, y in results), 'strict improvements')
