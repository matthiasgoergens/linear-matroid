"""Check one wave of transversal nominations, with key 0 cheapest.

Rows may be empty or repeated. Enumerate all ordered incidence systems
so the canonical matching's dependence on row indices is exercised.
"""
from itertools import product

from check_repeat_rows import canonical, incidence, indices
from check_transversal_nomination import greedy, nominees


def check(n, rows):
    m = len(rows)
    samples = range(1 << m)
    columns = incidence(n, rows)
    bases = [greedy(columns, s) for s in samples]
    mates = [canonical(columns, s, f) for s, f in enumerate(bases)]
    charges = []
    for s, f in enumerate(bases):
        removed = f | nominees(rows, f)
        assigned = []
        for i, row in enumerate(rows):
            y = mates[s | (1 << i)].get(i)
            if y is not None:
                assigned.append(1 << y)
            for x in indices(row & ~removed):
                # Even a rerouted assignment must pay with a removed key.
                assert y is not None and y < x and row & removed & (1 << y)
        charges.append(assigned)

    # Each row is charged at most once, even if many targets survive it.
    # Every row with a survivor that loses no cheaper non-hidden key
    # contributes one hidden assignment by the pointwise check above.
    for h in range(1 << n):
        add_load = [sum(bool(key & h) for key in ys) for ys in charges]
        sampled_load = [(f & h).bit_count() for f in bases]
        for b in (2, 4):
            # p = 1/b. Multiply expectations by b**m.
            mass = [(b - 1)**(m - s.bit_count()) for s in samples]
            gross = sum(w * a for w, a in zip(mass, add_load))
            net = sum(w * a for w, a in zip(mass, sampled_load))
            assert gross == b * net <= b**(m + 1) * h.bit_count()


if __name__ == "__main__":
    total = 0
    for n, limit in ((3, 4), (4, 3)):
        for m in range(1, limit + 1):
            for rows in product(range(1 << n), repeat=m):
                check(n, rows)
                total += 1
    print(total, "ordered systems, every sample, target and hidden set, p=1/2 and 1/4")
