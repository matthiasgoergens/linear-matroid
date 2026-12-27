"""Greedy-versus-adversary game on Phi = undetermined + log2(candidates)."""
import sys, math, random
from exact_small import rank_table_binary, rank_table_uniform

import os
STAR = os.environ.get("PHI", "") == "star"  # also count undetermined labels that are minimal or maximal in P

def game(name, n, rk, rng, random_prefix=0, truth=None):
    full = (1 << n) - 1
    R = rk[full]
    bases = [s for s in range(1 << n) if bin(s).count("1") == R and rk[s] == R]
    qrel = {}
    for G in bases:
        qrel[G] = [(g, y) for y in range(n) if not G >> y & 1
                   for g in range(n) if G >> g & 1 and rk[(G & ~(1 << g)) | 1 << y] == R]
    def add(below, a, b):
        nb = list(below); down = below[a] | 1 << a
        for x in range(n):
            if x == b or below[x] >> b & 1: nb[x] |= down
        return tuple(nb)
    def phi(below, cands):
        above = [0] * n
        for e in range(n):
            for x in range(n):
                if below[e] >> x & 1: above[x] |= 1 << e
        und = 0
        for e in range(n):
            lo = below[e]; hi = full & ~above[e] & ~(1 << e)
            if rk[lo | 1 << e] > rk[lo] and rk[hi | 1 << e] == rk[hi]:
                und += 1
                if STAR: und += (below[e] == 0) + (above[e] == 0)
        keep = []
        for G in cands:
            ok = True
            for g, y in qrel[G]:
                if below[g] >> y & 1: ok = False; break
            if ok:
                b2 = below
                for g, y in qrel[G]:
                    if b2[g] >> y & 1: ok = False; break
                    if not b2[y] >> g & 1: b2 = add(b2, g, y)
            if ok: keep.append(G)
        return und, keep
    P = tuple([0] * n)
    u, cands = phi(P, bases)
    for _ in range(random_prefix):
        pairs = [(a, b) for a in range(n) for b in range(n) if a != b
                 and not P[a] >> b & 1 and not P[b] >> a & 1]
        if not pairs: break
        a, b = rng.choice(pairs)
        P = add(P, a, b); u, cands = phi(P, bases)
    steps = 0; worst = 9.0
    while len(cands) > 1:
        p0 = u + math.log2(len(cands))
        best = None
        for a in range(n):
            for b in range(a + 1, n):
                if P[a] >> b & 1 or P[b] >> a & 1: continue
                outs = []
                for Q in (add(P, a, b), add(P, b, a)):
                    uq, cq = phi(Q, cands)
                    outs.append((p0 - uq - math.log2(len(cq)), Q, uq, cq))
                real = outs[0] if truth is None or truth[a] < truth[b] else outs[1]
                outs.sort(key=lambda t: t[0])
                if best is None or outs[0][0] > best[0][0]: best = (outs[0], real)
        worst = min(worst, best[0][0])
        _, P, u, cands = best[0] if truth is None else best[1]
        steps += 1
    print("%-26s n=%2d bases %5d  prefix %2d  game length %3d (%.2f n)  worst drop %.3f"
          % (name, n, len(bases), random_prefix, steps, steps / n, worst), flush=True)

if __name__ == "__main__":
    rng = random.Random(1)
    n = int(sys.argv[1])
    mats = [("U(%d,%d)" % (n // 2, n), rank_table_uniform(n // 2, n))]
    if n == 8:
        mats.append(("ext Hamming [8,4]", rank_table_binary([1, 2, 4, 8, 14, 13, 11, 7])))
    for k in range(3):
        r = n // 2
        vecs = [1 << i for i in range(r)] + [rng.randrange(1, 1 << r) for _ in range(n - r)]
        mats.append(("random binary #%d" % k, rank_table_binary(vecs)))
    if n == 14:  # set-maxima shape: 7 points of the Fano plane plus one label per line
        lines = [(1,2,3),(1,4,5),(1,6,7),(2,4,6),(2,5,7),(3,4,7),(3,5,6)]
        vecs = [1 << i for i in range(7)] + [sum(1 << (p - 1) for p in l) for l in lines]
        mats = [("Fano set-maxima matroid", rank_table_binary(vecs))]
    if n == 15:
        mats = [("PG(3,2), rank 4", rank_table_binary(list(range(1, 16))))]
    if os.environ.get("TRUTH"):
        # greedy on the potential against a fixed tight order instead of an adversary
        half = n // 2
        for label, dense in (("dyadic chain, true tight order", False),
                             ("random-prefix chain, true tight order", True)):
            vecs, pos = [0] * n, [0] * n
            for i in range(half):
                y = 1 << i
                if dense:
                    y |= rng.getrandbits(i) if i else 0
                else:
                    j = 1
                    while i - (1 << j) + 1 >= 0:
                        y |= 1 << (i - (1 << j) + 1); j += 1
                vecs[i], vecs[half + i] = 1 << i, y
                pos[i], pos[half + i] = 2 * i, 2 * i + 1
            game(label, n, rank_table_binary(vecs), rng, 0, pos)
        mats = []
    for name, rk in mats:
        for prefix in (0,):
            game(name, n, rk, rng, prefix)
