"""Check the hyperplane rank formula for the self-dual Reed-Muller matroid."""
from itertools import combinations
from math import comb


def rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            h = v.bit_length() - 1
            if h in basis:
                v ^= basis[h]
            else:
                basis[h] = v
                break
    return len(basis)


def columns(r, m):
    monos = [s for d in range(r + 1) for s in combinations(range(m), d)]
    cols = []
    for x in range(1 << m):
        v = 0
        for i, s in enumerate(monos):
            if all(x >> j & 1 for j in s):
                v |= 1 << i
        cols.append(v)
    return cols, len(monos)


for r in (1, 2, 3, 4):
    m = 2 * r + 1
    cols, dim = columns(r, m)
    n = 1 << m
    R = n // 2
    C = comb(2 * r, r)
    assert dim == R == rank(cols)
    hyper = [cols[x] for x in range(n) if not x & 1]
    rest = [cols[x] for x in range(n) if x & 1]
    rh, rc = rank(hyper), rank(rest)
    assert rh == rc == (R + C) // 2, (rh, rc)
    assert rh + rc - R == C
    # every affine hyperplane, by a random-free sweep over all nonzero a and bit b
    for a in range(1, 1 << m):
        for b in (0, 1):
            pts = [cols[x] for x in range(n) if bin(x & a).count("1") % 2 == b]
            assert rank(pts) == (R + C) // 2
    print(r, m, n, R, C, rh, "all", 2 * (n - 1), "affine hyperplanes agree")
