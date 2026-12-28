"""Check the rank bound for a quadric in the self-dual Reed-Muller matroid.

For q = x0 x1 + x2 x3 + ... (r products, m = 2r + 1 variables) and
B = {q = 1}, the claim is

    rank(B) <= |B| - P(r - 2, 2r),   P(k, v) = sum_{i <= k} C(v, i),

with |B| = n/2 - 2^r.  The written proof in FOR_CODEX.md gives this
with an extra slack of 2^r on the right; the check shows the slack is
not needed for r <= 5.  This is an exact inequality on small cases
and says nothing by itself about growth.
"""
from math import comb

from check_rm_hyperplane import columns, rank


def P(k, v):
    return sum(comb(v, i) for i in range(k + 1))


for r in (2, 3, 4, 5):
    m = 2 * r + 1
    n = 1 << m
    cols, dim = columns(r, m)
    C = comb(2 * r, r)

    def q(x):
        return sum((x >> (2 * i) & 1) & (x >> (2 * i + 1) & 1) for i in range(r)) % 2

    one = [cols[x] for x in range(n) if q(x)]
    zero = [cols[x] for x in range(n) if not q(x)]
    assert len(one) == n // 2 - (1 << r)
    r1, r0 = rank(one), rank(zero)
    bound = len(one) - P(r - 2, 2 * r)
    assert r1 <= bound, (r, r1, bound)
    hyper = (n // 2 + C) // 2
    assert r1 >= 0 and r0 >= hyper  # a larger set than a hyperplane cannot beat it
    print(r, n, "rank{q=1}", r1, "bound", bound, "rank{q=0}", r0,
          "hyperplane", hyper, "connectivity", r1 + r0 - n // 2)
