"""Exact optimal strategies for the row game of SEAL_LEVELS.md, Section 4.

m targets fall independently and uniformly into the q gaps below the
sorted list c_1 < ... < c_q; targets in one gap are ordered by index.
A strategy is any adaptive comparison tree on targets and list entries.
At a leaf, row t counts as tight when the consistent inputs imply
x_t < c_(g_t + 1), the claim of the true record.  Y counts tight rows
and T comparisons.  We maximise over ALL strategies, by dynamic
programming on knowledge states,

    E[log2(q) Y - T]      and      E[2^(log2(q) Y - T)],

and compare with the proved bounds m log2(2 - 1/q) and (2 - 1/q)^m.
"""
from functools import lru_cache
from itertools import product, combinations
from math import log2
import sys

sys.setrecursionlimit(100000)


def run(m, q):
    lam = log2(q)
    truths = list(product(range(q), repeat=m))
    index = {g: i for i, g in enumerate(truths)}
    full = (1 << len(truths)) - 1
    # coordinate masks: value[t][v] = truths with g_t == v
    value = [[sum(1 << index[g] for g in truths if g[t] == v) for v in range(q)]
             for t in range(m)]
    queries = []
    for t in range(m):
        for j in range(1, q):          # is x_t < c_j, i.e. g_t < j
            queries.append(sum(value[t][v] for v in range(j)))
    for s, t in combinations(range(m), 2):   # is x_s < x_t (ties by index)
        queries.append(sum(1 << index[g] for g in truths if g[s] <= g[t]))

    def tight_counts(state):
        # number of truths in the state with exactly k tight rows
        top = []
        for t in range(m):
            v = q - 1
            while not state & value[t][v]:
                v -= 1
            top.append(value[t][v])
        atleast = {}
        for k in range(m+1):
            for S in combinations(range(m), k):
                mask = state
                for t in S:
                    mask &= top[t]
                atleast[S] = bin(mask).count('1')
        exact = [0]*(m+1)
        for S in atleast:
            # inclusion-exclusion: truths tight exactly on S
            c = 0
            for k in range(len(S), m+1):
                for R in combinations(range(m), k):
                    if set(S) <= set(R):
                        c += (-1)**(k-len(S))*atleast[R]
            exact[len(S)] += c
        return exact

    @lru_cache(maxsize=None)
    def best(state):
        exact = tight_counts(state)
        size = bin(state).count('1')
        lin = lam*sum(k*c for k, c in enumerate(exact))
        expo = sum(q**k*c for k, c in enumerate(exact))
        for mask in queries:
            yes, no = state & mask, state & ~mask
            if yes and no:
                l1, e1 = best(yes)
                l2, e2 = best(no)
                lin = max(lin, l1 + l2 - size)
                expo = max(expo, (e1 + e2)/2)
        return lin, expo

    lin, expo = best(full)
    total = len(truths)
    lin, expo = lin/total, expo/total
    print(f'm={m} q={q}: max E[lam Y - T] = {lin:.4f} <= {m*log2(2-1/q):.4f};'
          f' max E[2^(lam Y - T)] = {expo:.4f} <= {(2-1/q)**m:.4f};'
          f' states {best.cache_info().currsize}')
    assert lin <= m*log2(2-1/q) + 1e-9 and expo <= (2-1/q)**m + 1e-9
    return lin, expo


if __name__ == '__main__':
    cases = [(1, 4), (1, 16), (1, 64), (2, 4), (2, 8), (2, 16), (3, 4)]
    if len(sys.argv) > 1:
        cases += [(3, 8)]
    for m, q in cases:
        run(m, q)
    print('row-game bounds hold for every strategy on all cases')
