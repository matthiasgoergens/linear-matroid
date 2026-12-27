"""For every partial order on a small matroid: is there a comparison whose
both outcomes lower  Phi = (#undetermined labels) + log2(#candidate bases)?"""
import sys, math, itertools
from exact_small import rank_table_binary, rank_table_uniform

def run(name, n, rk):
    full = (1 << n) - 1
    R = rk[full]
    bases = [s for s in range(1 << n) if bin(s).count("1") == R and rk[s] == R]
    # Q_G: for y not in G, g in fundamental circuit: g < y
    qrel = {}
    for G in bases:
        rel = []
        for y in range(n):
            if G >> y & 1: continue
            for g in range(n):
                if G >> g & 1 and rk[(G & ~(1 << g)) | 1 << y] == R:
                    rel.append((g, y))
        qrel[G] = rel
    def add(below, a, b):
        nb = list(below); down = below[a] | 1 << a
        for x in range(n):
            if x == b or below[x] >> b & 1: nb[x] |= down
        return tuple(nb)
    memo = {}
    def phi(below):
        if below in memo: return memo[below]
        above = [0] * n
        for e in range(n):
            for x in range(n):
                if below[e] >> x & 1: above[x] |= 1 << e
        und = 0
        for e in range(n):
            lo = below[e]; hi = full & ~above[e] & ~(1 << e)
            if rk[lo | 1 << e] > rk[lo] and rk[hi | 1 << e] == rk[hi]: und += 1
        cand = 0
        for G in bases:
            ok = True
            # consistent iff no relation of Q_G contradicts closure after adding all
            b2 = below
            for g, y in qrel[G]:
                if b2[g] >> y & 1: ok = False; break
                if not b2[y] >> g & 1: b2 = add(b2, g, y)
            if ok: cand += 1
        memo[below] = (und, cand)
        return memo[below]
    start = tuple([0] * n)
    seen = {start}; stack = [start]
    worst = (9, None)
    while stack:
        P = stack.pop()
        u, c = phi(P)
        if c == 1:
            assert u == 0
            continue
        p0 = u + math.log2(c)
        best = -9
        for a in range(n):
            for b in range(a + 1, n):
                if P[a] >> b & 1 or P[b] >> a & 1: continue
                drops = []
                for Q in (add(P, a, b), add(P, b, a)):
                    if Q not in seen: seen.add(Q); stack.append(Q)
                    uq, cq = phi(Q)
                    drops.append(p0 - uq - math.log2(cq))
                best = max(best, min(drops))
        if best < worst[0]: worst = (best, P, u, c)
    print("%-22s states %7d  worst guaranteed drop %.3f  (undetermined %d, candidates %d)"
          % (name, len(seen), worst[0], worst[2], worst[3]), flush=True)

if __name__ == "__main__":
    n = int(sys.argv[1])
    for r in range(1, n):
        run("U(%d,%d)" % (r, n), n, rank_table_uniform(r, n))
    named = {5: {"C5": [1, 2, 4, 8, 15], "triangle+parallel": [1, 2, 3, 3, 1]},
             6: {"K4": [3, 5, 6, 1, 2, 4], "Fano minus point": [1, 2, 3, 4, 5, 6],
                 "C6": [1, 2, 4, 8, 16, 31]}}
    for name, vecs in named.get(n, {}).items():
        run(name, n, rank_table_binary(vecs))
