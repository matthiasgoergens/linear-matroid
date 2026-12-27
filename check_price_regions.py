"""Exhaustive small instances of price-region calibration."""
from itertools import permutations, product, combinations_with_replacement
from functools import cache


def masks(levels, other):
    # At level i the strict inequality holds on an initial segment
    # of the other levels. The segment lengths are nondecreasing.
    for cuts in combinations_with_replacement(range(max(other)+2), max(levels)+1):
        yield sum(1 << x for x, (a, b) in enumerate(zip(levels, other)) if b < cuts[a])


def compile_menu(vectors):
    n = len(vectors)

    @cache
    def rank(X):
        span = {0}
        for i, v in enumerate(vectors):
            if X >> i & 1:
                span |= {u ^ v for u in span}
        return len(span).bit_length()-1

    full = (1 << n)-1
    bases = [x for x in range(full+1) if rank(x) == x.bit_count() == rank(full)]
    # All binary levels, including a constant price.
    parts = [(0,)*n] + [p for p in product(range(2), repeat=n) if min(p) < max(p)]
    menu = []
    for p in parts:
        regions = set()
        for other in parts:
            regions.update(masks(p, other))
            regions.update(masks(other, p))
        coeff = lambda b: sum(p[i] for i in range(n) if b >> i & 1)
        best = min(map(coeff, bases))
        menu.append((p, [b for b in bases if coeff(b) == best], regions))
    return menu, bases


def classify(p, cuts, order):
    return sum(1 << x for i, x in enumerate(order) if i < cuts[p[x]])


def choose(menu, sample, scale):
    # All penalty budgets equal, so just minimise the largest residual.
    choices = []
    for p, good, regions in menu:
        for cuts in combinations_with_replacement(range(len(sample)+1), max(p)+1):
            on_sample = classify(p, cuts, sample)
            for X in good:
                d = max(abs(scale*(on_sample & U).bit_count() - (X & U).bit_count())
                        for U in regions)
                choices.append((d, p, cuts, X))
    return min(choices)


def check(vectors):
    n = len(vectors)
    menu, bases = compile_menu(vectors)
    # Distinct threshold assignments and arbitrary tie breaks between layers.
    def records():
        for p, good, _ in menu:
            for cut in combinations_with_replacement(range(n+1), max(p)+1):
                for X in good:
                    yield tuple(cut[i] for i in p), X
    records = set(records())
    for (a, X), (b, Y) in product(records, repeat=2):
        U = sum(1 << i for i in range(n) if a[i] > b[i])
        assert (X & U).bit_count() <= (Y & U).bit_count()
    trials = exact = 0
    for order in permutations(range(n)):
        pos = {x: j+1 for j, x in enumerate(order)}
        G = min(bases, key=lambda b: sum(pos[i] for i in order if b >> i & 1))
        representable = any(Y == G and all((pos[i] <= a[i]) == bool(G >> i & 1)
                                           for i in order) for a, Y in records)
        for mask in range(-1, 1 << n):
            scale = 1 if mask == -1 else 2
            sample = [i for i in order if mask >> i & 1]
            score, p, cut, X = choose(menu, sample, scale)
            a = [pos[sample[cut[i]-1]] if cut[i] else 0 for i in p]
            H = sum(1 << x for x in order if pos[x] <= a[x])
            assert H & mask == classify(p, cut, sample)
            if representable:
                if scale == 1:
                    assert H == G and score == 0
                for b, Y in records:
                    if Y != G or not all((pos[i] <= b[i]) == bool(G >> i & 1)
                                        for i in order):
                        continue
                    for sign in (1, -1):
                        U = sum(1 << i for i in order if sign*(a[i]-b[i]) > 0)
                        deviation = abs((H & U).bit_count() - scale*(H & mask & U).bit_count())
                        assert ((H ^ G) & U).bit_count() <= score + deviation
                    break
            exact += H == G
            trials += 1
    print(vectors, len(records)**2, 'price pairs,', trials, 'fits,', exact, 'exact')


if __name__ == '__main__':
    check((1, 2, 3, 1))
    check((1, 1, 2, 2))
    check((0, 1, 2, 3))
