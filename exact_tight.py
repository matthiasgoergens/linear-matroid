#!/usr/bin/env python3
"""Exact deterministic comparison complexity under the promise that the
order is tight.

By section 23 of FRESH_EYES.md every input has the same optimum as its
tightening, so the promise problem is a lower bound for the real one and
contains its hidden structure.  For a binary matroid on n labels this
enumerates all tight orders and computes, by minimax over sets of still
possible orders, the least number of comparisons that determines the
optimum on every tight order.

Usage: exact_tight.py n samples seed [rank]
"""
import itertools
import random
import sys

sys.setrecursionlimit(100000)


def rank_table(vecs):
    n = len(vecs)
    tab = [0] * (1 << n)
    for s in range(1, 1 << n):
        ech = []
        for i in range(n):
            if s >> i & 1:
                v = vecs[i]
                for b in ech:
                    v = min(v, v ^ b)
                if v:
                    ech.append(v)
        tab[s] = len(ech)
    return tab


def tight_orders(n, rk):
    """Yield (order, optimum mask) for every tight order."""
    full = (1 << n) - 1
    out = []

    def grow(F, order, opt):
        if F == full:
            out.append((tuple(order), opt))
            return
        for x in range(n):
            if F >> x & 1:
                continue
            block = 0
            for z in range(n):
                if not F >> z & 1 and rk[F | 1 << x | 1 << z] == rk[F] + 1:
                    block |= 1 << z
            rest = [z for z in range(n) if block >> z & 1 and z != x]
            for perm in itertools.permutations(rest):
                grow(F | block, order + [x] + list(perm), opt | 1 << x)

    loops = 0
    for z in range(n):
        if rk[1 << z] == 0:
            loops |= 1 << z
    if loops:
        return None
    grow(0, [], 0)
    return out


def solve(n, orders):
    m = len(orders)
    less = {}
    for a in range(n):
        for b in range(n):
            if a != b:
                bits = 0
                for i, (o, _) in enumerate(orders):
                    if o.index(a) < o.index(b):
                        bits |= 1 << i
                less[a, b] = bits
    opts = [g for _, g in orders]
    pairs = [(a, b) for a in range(n) for b in range(a + 1, n)]
    memo = {}

    def settled(c):
        g = None
        i = 0
        while c:
            if c & 1:
                if g is None:
                    g = opts[i]
                elif opts[i] != g:
                    return False
            c >>= 1
            i += 1
        return True

    def D(c, budget):
        if settled(c):
            return 0
        if budget == 0:
            return 99
        hit = memo.get(c)
        if hit is not None and (hit[1] or hit[0] >= budget):
            return hit[0] if hit[1] else 99
        best = 99
        for a, b in pairs:
            c1 = c & less[a, b]
            c2 = c & less[b, a]
            if not c1 or not c2:
                continue
            lim = min(best - 1, budget) - 1
            if lim < 0:
                break
            d1 = D(c1, lim)
            if d1 > lim:
                continue
            d2 = D(c2, lim)
            best = min(best, 1 + max(d1, d2))
        if best <= budget:
            memo[c] = (best, True)
        else:
            memo[c] = (budget, False)
            best = 99
        return best

    start = (1 << m) - 1
    for budget in range(0, n * n):
        if D(start, budget) <= budget:
            return budget


def main():
    n, samples, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    fixed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    rng = random.Random(seed)
    best = {}
    hist = {}
    gaps = {}
    for _ in range(samples):
        R = fixed or rng.randrange(2, n - 1)
        vecs = [1 << i for i in range(R)] + [rng.randrange(1, 1 << R) for _ in range(n - R)]
        rk = rank_table(vecs)
        orders = tight_orders(n, rk)
        d = solve(n, orders)
        count = (len({g for _, g in orders}) - 1).bit_length()
        gaps[d - count] = gaps.get(d - count, 0) + 1
        hist[R, d] = hist.get((R, d), 0) + 1
        if d > best.get(R, (0,))[0]:
            best[R] = (d, vecs, len(orders))
    for key in sorted(hist):
        print("rank %d: %d comparisons for %d matroids" % (key[0], key[1], hist[key]))
    for g in sorted(gaps):
        print("minimax exceeds the counting bound by %d for %d matroids" % (g, gaps[g]))
    for R in sorted(best):
        print("rank %d worst: %d comparisons (n - R = %d), %d tight orders, vectors %s"
              % (R, best[R][0], n - R, best[R][2], best[R][1]))


if __name__ == "__main__":
    main()
