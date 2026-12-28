"""Enumerate overlapping price menus, testing histogram decoding and fitting."""
from itertools import permutations, product
from functools import cache


def owners(supports, prices):
    return tuple(min(s, key=lambda j: (prices[j], j)) for s in supports)


def masks(supports, other):
    k = 1 + max(map(max, supports))
    l = 1 + max(map(max, other))
    joint = [s + tuple(k+j for j in t) for s, t in zip(supports, other)]
    table = {}
    family = set()
    for order in permutations(range(k+l)):
        chosen = owners(joint, tuple(order.index(i) for i in range(k+l)))
        hist = tuple(chosen.count(i) for i in range(k+l))
        assert table.setdefault(hist, chosen) == chosen
        for side in (0, 1):
            family.add(sum(1 << x for x, j in enumerate(chosen) if (j < k) == side))
    return family


def classify(supports, prices, sample):
    return sum(1 << x for i, x in enumerate(sample) if i < min(prices[j] for j in supports[x]))


def fit(supports, regions, bases, sample, a):
    k = 1 + max(map(max, supports))
    options = []
    for cuts in product(range(len(sample)+1), repeat=k):
        p = tuple(min(cuts[j] for j in s) for s in supports)
        H = classify(supports, cuts, sample)
        cost = lambda b: sum(z for x, z in enumerate(p) if b >> x & 1)
        best = min(map(cost, bases))
        for X in bases:
            if cost(X) == best:
                gap = max(abs(a*(H & U).bit_count() - (X & U).bit_count()) for U in regions)
                options.append((gap, cuts, X))
    return min(options)


def check(v):
    n = len(v)
    E = (1 << n)-1

    @cache
    def rank(S):
        span = {0}
        for i, x in enumerate(v):
            if S >> i & 1:
                span |= {z ^ x for z in span}
        return len(span).bit_length()-1

    bases = [b for b in range(E+1) if rank(b) == b.bit_count() == rank(E)]
    rows = [0b00111, 0b11001, E]
    supports = [tuple(j for j, S in enumerate(rows) if S >> i & 1) for i in range(n)]
    regions = masks(supports, supports)

    @cache
    def solve(sample, a):
        return fit(supports, regions, bases, sample, a)

    cases = fully_covered = 0
    for order in permutations(range(n)):
        pos = {x: i+1 for i, x in enumerate(order)}
        cost = lambda b: sum(pos[x] for x in order if b >> x & 1)
        G = min(bases, key=cost)
        t = tuple(max((pos[x] for x in order if S & G & (1 << x)), default=0)
                  if rank(S) == (S & G).bit_count() else n for S in rows)
        true_prices = [min(t[j] for j in s) for s in supports]
        proxy = lambda b: sum(true_prices[x] for x in order if b >> x & 1)
        assert proxy(G) == min(map(proxy, bases))
        target = classify(supports, t, order)
        assert G & target == G
        fully_covered += G == target
        for S in range(-1, E+1):
            sample = tuple(x for x in order if S >> x & 1)
            a = 1 if S == -1 else 2
            gap, cuts, X = solve(sample, a)
            prices = tuple(pos[sample[j-1]] if j else 0 for j in cuts)
            H = classify(supports, prices, order)
            assert H & S == classify(supports, cuts, sample)
            p = [min(prices[j] for j in s) for s in supports]
            for side in (1, -1):
                U = sum(1 << x for x in order if side*(p[x]-true_prices[x]) > 0)
                assert U in regions
                dev = abs(a*(H & S & U).bit_count() - (H & U).bit_count())
                assert ((H ^ target) & U).bit_count() <= gap+dev+((target ^ G) & U).bit_count()
            if S == -1 and target == G:
                assert H == G
            cases += 1
    print(v, len(regions), 'regions,', fully_covered, 'covered orders,', cases, 'fits')


if __name__ == '__main__':
    check((1, 2, 3, 4, 5))
    check((1, 1, 2, 4, 4))
