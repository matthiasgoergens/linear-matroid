"""Exact remaining minimax cost D(P) versus the potentials of FRESH_EYES 13,
for every partial order P on a small matroid.

    nice uv run --no-project python explore_potential_exact.py 6
"""
import math
import sys

from exact_small import rank_table_binary, rank_table_uniform

sys.setrecursionlimit(1000000)


def run(name, n, rk):
    full = (1 << n) - 1
    R = rk[full]
    bases = [s for s in range(1 << n) if bin(s).count("1") == R and rk[s] == R]
    qrel = {G: [(g, y) for y in range(n) if not G >> y & 1 for g in range(n)
                if G >> g & 1 and rk[(G & ~(1 << g)) | 1 << y] == R] for G in bases}

    def add(below, a, b):
        nb = list(below)
        down = below[a] | 1 << a
        for x in range(n):
            if x == b or below[x] >> b & 1:
                nb[x] |= down
        return tuple(nb)

    def phis(below):
        above = [0] * n
        for e in range(n):
            for x in range(n):
                if below[e] >> x & 1:
                    above[x] |= 1 << e
        und = ends = 0
        for e in range(n):
            lo = below[e]
            hi = full & ~above[e] & ~(1 << e)
            if rk[lo | 1 << e] > rk[lo] and rk[hi | 1 << e] == rk[hi]:
                und += 1
                ends += (below[e] == 0) + (above[e] == 0)
        cand = 0
        for G in bases:
            b2 = below
            ok = True
            for g, y in qrel[G]:
                if b2[g] >> y & 1:
                    ok = False
                    break
                if not b2[y] >> g & 1:
                    b2 = add(b2, g, y)
            cand += ok
        return und, ends, cand

    memo = {}

    def D(P):
        if P in memo:
            return memo[P]
        u, e, c = phis(P)
        if c == 1:
            memo[P] = (0, u, e, c)
            return memo[P]
        best = 99
        for a in range(n):
            for b in range(a + 1, n):
                if P[a] >> b & 1 or P[b] >> a & 1:
                    continue
                best = min(best, 1 + max(D(add(P, a, b))[0], D(add(P, b, a))[0]))
        memo[P] = (best, u, e, c)
        return memo[P]

    D(tuple([0] * n))
    w1 = max((d / (u + math.log2(c)), d, u, c) for d, u, e, c in memo.values() if c > 1)
    w2 = max((d / (u + e + math.log2(c)), d, u, e, c) for d, u, e, c in memo.values() if c > 1)
    print("%-20s start D=%d | max D/Phi %.3f (D=%d, undetermined %d, candidates %d)"
          " | max D/Phi* %.3f (D=%d, und %d, ends %d, cand %d)"
          % ((name, memo[tuple([0] * n)][0]) + w1 + w2), flush=True)


if __name__ == "__main__":
    n = int(sys.argv[1])
    for r in range(1, n // 2 + 1):
        run("U(%d,%d)" % (r, n), n, rank_table_uniform(r, n))
    named = {5: {"C5": [1, 2, 4, 8, 15], "PG(1,2)+2": [1, 2, 3, 1, 2]},
             6: {"K4": [3, 5, 6, 1, 2, 4], "six Fano points": [1, 2, 3, 4, 5, 6],
                 "two triangles": [1, 2, 3, 4, 8, 12],
                 "3 points + 3 lines": [1, 2, 4, 3, 5, 6]}}
    for name, vecs in named.get(n, {}).items():
        run(name, n, rank_table_binary(vecs))
