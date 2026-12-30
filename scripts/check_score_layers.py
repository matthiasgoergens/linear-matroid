"""Every two-threshold score and perturbation on binary [I2 | A]."""
from itertools import combinations, product
from check_stable_cells import greedy


def run():
    cases = sharp = infeasible = 0
    e = range(4)
    b = frozenset(range(2))
    x = frozenset(range(2, 4))
    scores = list(product(range(3), repeat=4))
    for a, c in product(range(4), repeat=2):
        cols = [1, 2, a, c]
        def legal(s):
            h = b ^ s
            if len(h) != 2 or greedy(cols, h) != h:
                return False
            return all(greedy(cols, h - {j} | {i}) != h - {j} | {i}
                       for j in h for i in set(e)-h if (i in b) == (j in b) and i < j)

        true = [f for f in scores if all(legal(frozenset(j for j in e if f[j] >= i))
                                        for i in (1, 2))]
        for slots in combinations(e, 2):
            r, s = iter(sorted(b)), iter(sorted(x))
            order = [next(r if i in slots else s) for i in e]
            g = greedy(cols, order)
            for z in scores:
                p = set()
                for level in set(z):
                    layer = [j for j in order if z[j] == level]
                    forced = [j for j in e if (z[j] < level and j in b) or
                              (z[j] > level and j in x)]
                    p.update(greedy(cols, forced + layer).intersection(layer))
                for f in true:
                    d = sum(abs(f[j]-z[j]) for j in e)
                    extra = sum((j in g) == ((j in b) == (z[j] > f[j]))
                                for j in e if f[j] != z[j])
                    assert len(p ^ g) <= d + extra <= 2*d, (cols, order, f, z, p, g)
                    cases += 1
                    sharp += (d > 0 and len(p ^ g) == 2*d)
                    infeasible += (len(p) != len(g))
    print(cases, 'tests,', sharp, 'sharp,', infeasible, 'changed cardinality')


if __name__ == '__main__':
    run()
