"""All four-key matroid ranks, the star obstruction and signed rounding."""
from fractions import Fraction as Q
from itertools import product, permutations
from check_packet_greedy import subsets

E = frozenset(range(4))
L = E - {0}
sets = sorted(subsets(E), key=len)


def deficit(r, i, j):
    return r[frozenset([i])] + r[frozenset([j])] - r[frozenset([i, j])]


def star(r):
    return sum(deficit(r, 0, i) for i in L) - sum(
        deficit(r, i, j) for i in L for j in L if i < j) - r[frozenset([0])]


def ranks(r):
    if len(r) == len(sets):
        assert star(r) <= 0
        return 1
    s = sets[len(r)]
    low = max(r[s-{i}] for i in s)
    high = min([r[s-{i}]+1 for i in s] + [
        r[s-{i}]+r[s-{j}]-r[s-{i,j}] for i in s for j in s if i < j])
    return sum(ranks({**r, s: v}) for v in range(low, high+1))


def increments(r, order):
    a = frozenset()
    result = {}
    for x in order:
        result[x] = r[a | {x}]-r[a]
        a = a | {x}
    return result


def check():
    assert ranks({frozenset(): 0}) == 68
    terms = [(1, E, 2), (1, E, 1), (1, L, 2), (-1, L, 1)]
    f = {s: sum(a*min(len(t & s), k) for a, t, k in terms) for s in sets}
    assert star(f) == 1
    assert all(f[s] <= f[s|t] and f[s]+f[t] >= f[s|t]+f[s&t]
               for s in sets for t in sets)
    # Split positive and negative coefficients to exercise all four coins.
    for order in permutations(E):
        true = increments(f, order)
        rows = [increments({s: min(len(t&s), k) for s in sets}, order)
                for _, t, k in terms]
        for x in E:
            values = [a*r[x] for (a, _, _), r in zip(terms, rows)]
            # Half of every term is deterministic, half is forecast by a fair coin.
            err = [sum((Q(1, 2)+b)*v for b, v in zip(bits, values))-true[x]
                   for bits in product(range(2), repeat=len(terms))]
            assert sum(err) == 0
            assert sum(z*z for z in err) == len(err)*sum(v*v for v in values)/4
    print('68 ranks, signed star, 24 orders and all rounding masks passed')


if __name__ == '__main__':
    check()
