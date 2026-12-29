"""Check the binary probe construction, optional rank padding and greedy readout."""
from itertools import permutations
from random import Random


def rank(cols, labels):
    pivots = {}
    for x in labels:
        v = cols[x]
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def dual(cols, basis):
    # The supplied basis has identity columns.
    rest = sorted(cols.keys() - set(basis))
    out = {x: 1 << i for i, x in enumerate(rest)}
    for j, x in enumerate(basis):
        assert cols[x] == 1 << j
        out[x] = sum(out[y] for y in rest if cols[y] & (1 << j))
    return out, rest


def add(cols, x, support):
    assert rank(cols, support) == len(support)
    cols[x] = 0
    for y in support:
        cols[x] ^= cols[y]


def greedy(r, order):
    b = set()
    for x in order:
        if r(b | {x}) > len(b):
            b.add(x)
    return b


def check(ycols, rng):
    X, Y = {0, 1}, {2, 3}
    old = X | Y
    orig = dict(enumerate([1, 2, *ycols]))
    supports = [a for side in (X, Y) for a in [*({x} for x in side), side] * 4]
    d = len(supports)
    P = set(range(4, 4+d))
    Z = {p+d for p in P}
    m = orig.copy()
    for p in P:
        add(m, p, supports[p-4])
    star, basis = dual(m, sorted(X))
    for p in P:
        add(star, p+d, supports[p-4] | {p})
    h, _ = dual(star, basis)
    for side in (X, Y):
        b = side | {p+d if supports[p-4] <= side else p for p in P}
        assert rank(h, b) == rank(star, b) == len(b) == d+2
    for k in (0, 3):
        C = set(range(-k, 0))
        E = set(range(-2*k, -k))
        all_labels = set(h) | C | E

        def padded(a, cols=h, end=E):
            return min(len(a), k+rank(cols, a & cols.keys())+len(a & end), k+d+2)

        for order in permutations(old):
            b = greedy(padded, [*C, *Z, *order, *P, *E])
            assert b == C | Z | greedy(lambda a: rank(orig, a), order)
        for _ in range(100):
            order = rng.sample(sorted(all_labels), len(all_labels))
            a = set(order[:rng.randrange(len(order)+1)])
            assert padded(a, star, C) == len(a)+padded(all_labels-a)-(k+d+2)
            target = greedy(lambda a: rank(orig, a), [x for x in order if x in old])
            assert len(target ^ (greedy(padded, order) & old)) <= 2*(d+k)
        for dual_side, context in [(False, C | Z), (True, E)]:
            def r(a):
                return padded(a, star, C) if dual_side else padded(a)

            for x in old:
                circuits = []
                for p in P:
                    a = supports[p-4] | {p} | ({p+d} if dual_side else set())
                    if x in a:
                        assert r(context | a) == len(context)+len(a)-1
                        assert all(r(context | (a-{y})) == r(context | a) for y in a)
                        circuits.append(a)
                for mate in all_labels - context - {x}:
                    assert set.intersection(*(a for a in circuits if mate not in a)) == {x}


if __name__ == "__main__":
    rng = Random(17)
    for pair in permutations([1, 2, 3], 2):
        check(pair, rng)
    print("6 binary inputs, 2 padding sizes, all original orders and blockmates passed")
