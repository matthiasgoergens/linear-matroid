"""Check one-sided release identities and a two-sided expansion example."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from random import Random

from check_batch_updates import binary_bases
from check_boundary import greedy


def subsets(labels, size=None):
    sizes = range(len(labels)+1) if size is None else [size]
    for k in sizes:
        yield from map(frozenset, combinations(labels, k))


def trial(columns, order):
    bases = binary_bases(columns)
    stats = Counter(instances=1)

    @lru_cache(None)
    def free(forced):
        return frozenset(greedy(columns, forced, order))

    for B in bases:
        for S in subsets(B):
            rows = B - S
            old = free(rows)
            A = rows | old
            assert A in bases and old.isdisjoint(rows)
            for T in subsets(A):
                U = T & rows
                expanded = free(B - (S | U))
                assert old <= expanded
                assert free(A - T) == (expanded - old) | (T & old)
                stats['compositions'] += 1
                stats['mixed releases'] += bool(U and T & old and A != B)

    for B, D in combinations(bases, 2):
        for common in subsets(B & D):
            for extra in subsets(B - D):
                j = len(extra)
                left = free(common | extra)
                for other in subsets(D - B, j):
                    right = free(common | other)
                    assert len(left - right) == len(right - left) <= j
                    stats['couplings'] += 1
                    stats['tight positive'] += len(left - right) == j > 0
    return stats


def expansion(m):
    # The cycle b,c_1,...,c_m,x has a binary representation with c_i
    # and x as unit columns. Add m copies of their sum parallel to b.
    c = set(range(m+1, 2*m+1))
    x = 2*m+1
    B = c | {x}
    G = c | {0}
    columns = [(1 << (m+1))-1]*(m+1) + [1 << i for i in range(m+1)]
    labels = range(len(columns))
    assert greedy(columns, (), labels) == G
    assert greedy(columns, (), sorted(B)) == B
    totals = Counter()
    for frozen in subsets(labels):
        fixed = frozen & B
        answer = fixed | greedy(columns, fixed, [i for i in labels if i not in frozen])
        assert len(answer) == len(G)
        assert (0 not in answer) == (0 in frozen or B <= frozen)
        assert len(c - answer) == (x in fixed and not c <= fixed
                                   and not set(range(m+1)) <= frozen)
        totals[len(frozen)] += len(G - answer)
    # Verify for all u. Expand each u^a as u^a (u + (1-u))^(n-a)
    # and compare the coefficient of u^k (1-u)^(n-k) for every k.
    n = len(labels)
    for k in range(n+1):
        def coeff(a):
            return comb(n-a, k-a) if k >= a else 0
        assert totals[k] == 2*coeff(1) - 2*coeff(m+2) + coeff(2*m+2)
    return 1 << len(labels)


if __name__ == '__main__':
    rng = Random(1452)
    total = trial(range(1, 8), range(7))  # Fano
    for _ in range(100):
        n = rng.randint(3, 8)
        columns = [rng.getrandbits(rng.randrange(1, 6)) for _ in range(n)]
        total.update(trial(columns, rng.sample(range(n), n)))
    total['freeze patterns'] = sum(expansion(m) for m in range(1, 7))
    assert total['mixed releases'] and total['tight positive']
    print(dict(total))
