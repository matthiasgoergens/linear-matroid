"""All labelled matroids through size five, every initial sum of two bases."""
from itertools import combinations
from collections import Counter
from math import comb


def matroids(n, bits):
    for r in range(n+1):
        level = [sum(t) for t in combinations([1 << i for i in range(n)], r)]
        for mask in range(1, 1 << len(level)):
            bases = {b for i, b in enumerate(level) if mask >> i & 1}
            if all(any((a ^ i ^ j) in bases for j in bits if b & ~a & j)
                   for a in bases for b in bases for i in bits if a & ~b & i):
                yield bases


def check(n, bits, bases, stats):
    stats['matroids'] += 1
    e = (1 << n)-1
    sets = range(e+1)
    counts = sorted({tuple(int(bool(a & i))+int(bool(b & i)) for i in bits)
                     for a in bases for b in bases}, reverse=True)
    g = sum(i for i, x in zip(bits, counts[0]) if x == 2)
    rank = [max((x & b).bit_count() for b in bases) for x in sets]
    def code(c):
        return sum(v*3**j for j, v in enumerate(c))
    keys = set(map(code, counts))
    arcs = {c: [(1 << i, 1 << j) for i in range(n) for j in range(i)
                if c[i] and c[j] < 2 and code(c)-3**i+3**j in keys] for c in counts}
    cache = {}
    for start in counts:
        stats['starts'] += 1
        opt = [None]*len(sets)
        for c in counts:
            diff = sum(i for i, a, b in zip(bits, start, c) if a != b)
            for s in sets:
                if not diff & ~s and opt[s] is None:
                    opt[s] = c
        totals = Counter()
        layer = [Counter() for _ in range(n+1)] + [Counter(), Counter()]
        for s, c in enumerate(opt):
            stats['samples'] += 1
            # Test both one-sided release inequalities on every larger mask.
            up = [max(opt[s | i][j]-v, 0) for j, (v, i) in enumerate(zip(c, bits))]
            down = [max(v-opt[s | i][j], 0) for j, (v, i) in enumerate(zip(c, bits))]
            t = s
            while True:
                later = opt[t]
                assert sum(max(later[j]-c[j], 0) for j in range(n) if s >> j & 1) <= sum(
                    down[j] for j in range(n) if t >> j & 1)
                assert sum(max(c[j]-later[j], 0) for j in range(n) if s >> j & 1) <= sum(
                    up[j] for j in range(n) if t >> j & 1)
                stats['nested'] += 1
                if t == e:
                    break
                t = (t+1) | s
            h = sum(i for i in bits if opt[s | i] != c)
            neutral = e ^ (s | h)
            edges = [(i, j) for i, j in arcs[c] if i & neutral and j & neutral]
            top = [(i, j) for i, j in combinations(bits, 2) if i & s and j & s
                   and opt[s ^ i] == opt[s ^ j] != c]
            assert len({v for t in top for v in t}) == 2*len(top)
            k = sum(abs(a-b) for a, b in zip(c, start))//2
            assert len(top) <= k
            for i, j in edges:
                assert opt[s | i | j] != c
            a = s | max((x for x in sets if not x & ~neutral and
                         all(not i & x or not j & x for i, j in edges)), key=int.bit_count)
            if (c, a) not in cache:
                tight = [x for x in sets if sum(v for v, i in zip(c, bits) if i & x) == 2*rank[x]]
                face = [b for b in bases if all((b & x).bit_count() == rank[x] for x in tight)]
                def kr(x):
                    return max((b & x).bit_count() for b in face)
                p = sum({j for i, j in arcs[c] if i & a})
                q = p | sum(i for i in bits if i & a and kr(p | i) > kr(p))
                cache[c, a] = (q ^ g).bit_count()
            err = cache[c, a]
            assert 2*err+c.count(1) <= 2*(n-a.bit_count())
            mass = 3**(n-s.bit_count())
            for key, x in zip('ehmkdv', [len(edges), h.bit_count(), len(top), k,
                                         sum(a != b for a, b in zip(start, c)), err]):
                totals[key] += mass*x
                layer[s.bit_count()][key] += x
        assert totals['e'] == 9*totals['m']
        assert totals['h'] == 3*totals['d']
        excess = 2*16*totals['k'] - start.count(1)*4**n
        assert 2*totals['v'] <= excess
        if start.count(1) == n:
            assert 4*totals['v'] <= excess
        for j in range(n+1):
            d = layer[j]
            assert d['h'] == layer[j+1]['d'] and d['e'] == layer[j+2]['m']
            if j:
                assert (n-j+1)*layer[j-1]['k'] >= (j-2)*d['k']
            if j < 2:
                continue
            den = j*(j-1)
            gap = 2*n*(n-1)*d['k'] - start.count(1)*comb(n,j)*den
            assert 2*d['v']*den <= gap
            if start.count(1) == n:
                assert 6*n*d['v']*den <= (n+2*j)*gap
        stats['tight'] += 2*totals['v'] == excess


if __name__ == '__main__':
    stats = Counter()
    for n in range(1, 6):
        bits = [1 << i for i in range(n)]
        for bases in matroids(n, bits):
            check(n, bits, bases, stats)
    print(stats)
