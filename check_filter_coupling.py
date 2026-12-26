"""Exact tests for virtual masks, single-centre updates and the paired example."""
from itertools import product
from math import comb
from fractions import Fraction as Q


def check(columns):
    n = len(columns)
    full = (1 << n) - 1

    def greedy(s):
        span = {0}
        ans = 0
        for i, x in enumerate(columns):
            if s >> i & 1 and x not in span:
                ans |= 1 << i
                span |= {y ^ x for y in span}
        return ans

    g = [greedy(s) for s in range(full + 1)]
    # Four overlapping groups on a cycle. A label is included when either
    # incident edge is active. Condition on inclusion by a fresh nonempty pair.
    groups = [(1 << i) | (1 << ((i+1) % n)) for i in range(n)]
    samples = [sum(1 << i for i in range(n)
                   if mask & groups[i]) for mask in range(full+1)]
    counts = [0]*n
    for mask, s in enumerate(samples):
        for i in range(n):
            bit = 1 << i
            a, b = 1 << i, 1 << ((i+1) % n)
            for pair in (a, b, a | b):
                t = samples[(mask & ~(a | b)) | pair]
                u = s | t
                assert t & bit
                assert g[u] == greedy(g[s] | (u & ~s))
                assert (g[full] & bit) <= (g[u] & bit) <= (g[t] & bit)
                assert (g[u] & ~g[s]).bit_count() <= g[t & ~s].bit_count()
                counts[i] += int(bool(g[u] & bit))
    assert sum(counts) <= 4 * sum(g[t].bit_count() for t in samples)


def paired(m):
    # n=2m, extra capacity n/32. Exact score at q=1/4.
    q, n, h = Q(1, 4), 2*m, m//16
    def mean(grouped):
        rank = 0
        for doubles in range(m+1):
            for singles in range(m-doubles+1):
                if grouped and singles:
                    continue
                if grouped:
                    mass = comb(m, doubles)*q**doubles*(1-q)**(m-doubles)
                else:
                    mass = (comb(m, doubles)*comb(m-doubles, singles)*
                            2**singles*q**(2*doubles+singles)*
                            (1-q)**(n-2*doubles-singles))
                rank += mass*min(m, singles+2*doubles, singles+doubles+h)
        return 1-q-rank/(n*q)
    assert mean(True) >= Q(1, 8)
    print(n, float(mean(False)), float(mean(True)))


if __name__ == '__main__':
    for cols in product(range(8), repeat=4):
        check(cols)
    print('4096 binary inputs, all cycle masks and conditional redraws')
    for m in (16, 32, 64):
        paired(m)
