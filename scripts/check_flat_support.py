"""Check support accounting at arbitrary bucket boundaries and basis trimming."""
from collections import Counter
from itertools import combinations, permutations
from check_flat_split import bits, matroids, parts


def scan(f, order, a, s):
    g = {}
    for x in order:
        if x & s:
            g[x] = f[a | x] - f[a]
            a |= x
    return g


def check(f, order, stats):
    whole = sum(order)
    g = scan(f, order, 0, whole)
    root = sum(x for x in order if f[x] > 0)
    for gaps in range(1 << (len(order)-1)):
        b = {x: (gaps & ((1 << i)-1)).bit_count() for i, x in enumerate(order)}
        t = {}
        for j in range(max(b.values()) + 1):
            p = sum(x for x in order if b[x] <= j)
            for x in bits(root):
                if f[p | x] == f[p]:
                    t.setdefault(x, j)
        starts = list(parts(f, 0, root))
        ends = []

        def visit(a, s, l, u):
            assert scan(f, order, a, s) == {x: g[x] for x in bits(s)}
            d = sum(g[x] > 0 for x in bits(s))
            assert d > 0
            if s.bit_count() <= 2:
                ends.append((d, 0, d))
                return
            if l == u:
                kept = sum(x for x in bits(s) if b[x] == l)
                assert all(g[x] == 0 for x in bits(s ^ kept))
                assert scan(f, order, a, kept) == {x: g[x] for x in bits(kept)}
                kids = finished = 0
                for part in parts(f, a, kept):
                    pos = sum(g[x] > 0 for x in bits(part))
                    assert pos
                    if part.bit_count() > 2:
                        kids += 1
                    else:
                        finished += pos
                ends.append((d, kids, finished))
                stats['deleted'] += (s ^ kept).bit_count()
                return
            z = (l + u) // 2
            low = sum(x for x in bits(s) if t[x] <= z)
            for part in parts(f, a, low):
                visit(a, part, l, z)
            for part in parts(f, a | low, s ^ low):
                visit(a | low, part, z+1, u)

        for start in starts:
            visit(0, start, 0, max(b.values()))
        marks = len(ends)-len(starts)
        assert sum(d for d, _, _ in ends) == sum(v > 0 for v in g.values())
        assert marks + sum(d-k-fn for d, k, fn in ends) <= sum(d for d, _, _ in ends)-len(starts)
        stats['calls'] += 1
        stats['marks'] += marks


def trim(f, order, stats):
    whole = sum(order)
    dual = [s.bit_count()+f[whole ^ s]-f[whole] for s in range(whole+1)]
    winners = lambda r, o, s: sum(x for x, v in scan(r, o, 0, s).items() if v)
    best = winners(f, order, whole)
    for b in range(whole+1):
        if b.bit_count() != f[b] or f[b] != f[whole]:
            continue
        outside = winners(f, order, whole ^ b)
        inside = winners(dual, order[::-1], b)
        assert outside.bit_count() == inside.bit_count() == f[whole ^ b]
        forced = b ^ inside
        live = inside | outside
        result = forced | sum(x for x, v in scan(f, order, forced, live).items() if v)
        assert result == best
        stats['trims'] += 1


if __name__ == '__main__':
    stats = Counter()
    ranks = list(matroids(4))
    for order in permutations(bits(15)):
        for f in ranks:
            check(f, order, stats)
            trim(f, order, stats)
        for sets in combinations(range(1, 16), 3):
            f = [sum(10**(3*i) for i, s in enumerate(sets) if x & s) for x in range(16)]
            check(f, order, stats)
    print(stats)
