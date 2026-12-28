"""Exhaustive checks of the one-solve version of blocker removal."""
from itertools import combinations_with_replacement

from check_repeat_rows import incidence, canonical, indices
from check_transversal_nomination import greedy


def check(n, rows, d):
    m = len(rows)
    samples = range(1 << m)
    bundles = [(2**d-1) << (d*i) for i in range(m)]
    columns = incidence(n, [r for r in rows for _ in range(d)])
    slots = [sum(bundles[i] for i in indices(s)) for s in samples]
    f = [greedy(columns, t) for t in slots]
    mates = [canonical(columns, t, a) for t, a in zip(slots, f)]
    for s in samples:
        for i, row in enumerate(rows):
            lo, hi = s & ~(1 << i), s | (1 << i)
            assert not f[lo] & ~f[s]
            for x in indices(row):
                cheaper = row & ((1 << x)-1)
                if (cheaper & ~f[s]).bit_count() < d:
                    continue
                assert (cheaper & ~f[lo]).bit_count() >= d
                used = sum(1 << mates[hi][j] for j in indices(bundles[i]))
                assert used & ~cheaper == 0
                for h in range(1 << n):
                    if (cheaper & ~h).bit_count() < d:
                        assert used & h



if __name__ == '__main__':
    num = 0
    for n, limit in ((4, 3), (5, 2)):
        for m in range(1, limit+1):
            for rows in combinations_with_replacement(range(1 << n), m):
                for d in range(1, 4):
                    check(n, rows, d)
                    num += 1
    print(num, 'bundle systems, all targets, samples and hidden sets')
