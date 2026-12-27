"""Check the exact group-price formula by enumeration of small matroids."""
from itertools import permutations, product
from functools import cache


def check(v, groups):
    n = len(v)
    E = (1 << n)-1
    @cache
    def rank(S):
        span = {0}
        for i, x in enumerate(v):
            if S >> i & 1:
                span |= {z ^ x for z in span}
        return len(span).bit_length()-1

    k = len(groups)
    unions = [sum(g for i, g in enumerate(groups) if z >> i & 1) for z in range(1 << k)]
    assert unions[-1] == E and sum(g.bit_count() for g in groups) == n
    bases = [b for b in range(E+1) if b.bit_count() == rank(E) == rank(b)]
    relaxed = [b for b in range(E+1) if b.bit_count() == rank(E)
               and all((b & U).bit_count() <= rank(U) for U in unions)]
    def counts(b):
        return tuple((g & b).bit_count() for g in groups)
    assert set(map(counts, bases)) == set(map(counts, relaxed))
    options = []
    for p in product(range(n+1), repeat=k):
        cost = lambda Y: sum(i*j for i, j in zip(counts(Y), p))
        val = min(map(cost, bases))
        options.append((p, {counts(Y) for Y in bases if cost(Y) == val}))

    worst = 0
    for seq in permutations(range(n)):
        def weight(X):
            return sum(i for i, x in enumerate(seq) if X >> x & 1)
        G = min(bases, key=weight)
        R = min(relaxed, key=weight)
        cuts = [sum(1 << x for x in seq[:j]) for j in range(n+1)]
        arcs = [(x, y) for x in seq if G >> x & 1 for y in seq if not G >> y & 1
                if G ^ (1 << x) ^ (1 << y) in bases]
        best = 2*n
        ignored = n
        for p, tables in options:
            H = sum(cuts[j] & g for j, g in zip(p, groups))
            prices = [next(j for j, g in zip(p, groups) if g >> x & 1) for x in range(n)]
            bad = [(1 << x) | (1 << y) for x, y in arcs if prices[x] > prices[y]]
            for Z in range(E+1):
                if Z.bit_count() < ignored and not (G ^ H) & ~Z and all(Z & edge for edge in bad):
                    ignored = Z.bit_count()
            b = counts(H)
            error = min(sum(abs(i-j) for i, j in zip(b, t)) for t in tables)
            best = min(best, (G ^ H).bit_count() + error)
        assert best == (G ^ R).bit_count()
        assert best <= 2*ignored
        worst = max(worst, best)
    print(v, groups, len(bases), len(relaxed), 'max error', worst)


if __name__ == '__main__':
    check((1,1,2), (1,6))
    check((1,2,3,4,5), (7,24))
    check((1,1,2,2,4), (5,10,16))
    check((0,1,2,3,4), (9,18,4))
