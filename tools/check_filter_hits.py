"""Exhaust the two-sided basis filter on small represented matroids."""
from functools import cache
from itertools import permutations, product


def check(q, r, c, entries):
    n = r + c
    all_bits = (1 << n) - 1
    basis = (1 << r) - 1
    unit = [1 << i for i in range(n)]
    columns = [tuple(int(i == j) for i in range(r)) for j in range(r)]
    columns += [entries[j*r:(j+1)*r] for j in range(c)]

    @cache
    def rank(mask):
        pivots = {}
        for bit, col in zip(unit, columns):
            if not mask & bit:
                continue
            for i in range(r):
                val = col[i]
                if not val:
                    continue
                if i not in pivots:
                    pivots[i] = tuple(v * pow(val, -1, q) % q for v in col)
                    break
                col = tuple((x-val*y) % q for x, y in zip(col, pivots[i]))
        return len(pivots)

    neighbours = [0] * n
    for i in range(r):
        for j in range(r, n):
            if columns[j][i]:
                neighbours[i] |= unit[j]
                neighbours[j] |= unit[i]

    @cache
    def diameter(w, live):
        bases = []
        full = rank(w | live)
        k = full - rank(w)
        a = live
        while True:
            if a.bit_count() == k and rank(w | a) == full:
                bases.append(a)
            if not a:
                break
            a = (a-1) & live
        return max((b & ~a).bit_count() for a in bases for b in bases)

    cores = set()
    for t in range(1 << n):
        touched = 0
        for bit, nbr in zip(unit, neighbours):
            if t & bit:
                touched |= nbr
        if t & ~touched:
            continue
        live = touched & ~t
        w = (t & ~basis) | (basis & ~touched)
        cores.add((live.bit_count(), diameter(w, live)))

    def extremum(order, ground):
        return next(x for x in order if x & ground)

    rows = [unit[i] | neighbours[i] for i in range(r)]
    cols = [unit[i] | neighbours[i] for i in range(r, n)]
    transcripts = set()
    for order in permutations(unit):
        w = z = 0
        for row in rows:
            w |= extremum(order, row)
        for col in cols:
            z |= extremum(reversed(order), col)
        assert not w & z
        live = all_bits ^ (w | z)
        transcripts.add((live.bit_count(), diameter(w, live)))
    for i in range(2):
        assert max(t[i] for t in transcripts) == max(t[i] for t in cores), entries

    # Outside columns whose supports overlap must be parallel.
    exact = all(not (neighbours[i] & neighbours[j]) or rank(unit[i] | unit[j]) == 1
                for i in range(r, n) for j in range(i+1, n))
    assert exact == all(d == 0 for _, d in transcripts), entries
    return exact


if __name__ == '__main__':
    for q, r, c in [(2, 3, 3), (3, 2, 2)]:
        count = sum(check(q, r, c, entries)
                    for entries in product(range(q), repeat=r*c))
        print(f'GF({q}), {r} x {c}: {q**(r*c)} matrices passed, {count} exact')
