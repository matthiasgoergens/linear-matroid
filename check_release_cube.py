"""All orders and releases of binary representations [I | A] in rank two."""
from itertools import product, permutations
from fractions import Fraction as Q


def check(cols, order):
    rows = frozenset((0, 1))
    subsets = [frozenset(), frozenset([0]), frozenset([1]), rows]
    F = {}
    for s in subsets:
        span = {0}
        free = set()
        for i in list(rows-s)+[i for i in order if i not in rows-s]:
            if cols[i] not in span:
                span |= {x ^ cols[i] for x in span}
                if i in s or i not in rows:
                    free.add(i)
        F[s] = free
    Z = {s: frozenset(i for i in rows if i not in F[s | {i}]) for s in subsets}
    p, q = Q(2, 5), Q(1, 4)
    for s in subsets:
        for i in rows - Z[s]:
            assert Z[s | {i}] == Z[s - {i}] == Z[s]
        for x in subsets:
            assert len(x & s & Z[s]) <= len(F[x]-rows)
    for x in subsets:
        for fixed in subsets:
            if fixed & x:
                continue
            old, new = {}, {}
            for t in subsets:
                if not t <= x:
                    continue
                z = Z[t | fixed]
                ratio = (q/p)**len(t & z)*((1-q)/(1-p))**len((x-t) & z)
                old[z] = old.get(z, 0) + ratio*p**len(t)*(1-p)**len(x-t)
                new[z] = new.get(z, 0) + q**len(t)*(1-q)**len(x-t)
            assert old == new


if __name__ == '__main__':
    n = 0
    for extras in product(range(4), repeat=3):
        for order in permutations(range(5)):
            check((1, 2)+extras, order)
            n += 1
    print(n, "representation/order pairs passed")
