#!/usr/bin/env python3
"""Is the block structure of a tight order robust to moving a single?

For tight orders whose blocks have one or two labels, section 18 of
FRESH_EYES.md shows the pairing is a function of the set U of singles.
This asks how far two pairings can be when their sets of singles are
close: for random binary matroids on n labels it enumerates every maximal
flag with blocks of size at most two, and reports, for each distance
d = |U symmetric difference U'|, the largest number of pairs of one
pairing that are not pairs of the other.

Usage: explore_block_robust.py n rank samples seed
"""
import random
import sys


def rank(vs):
    basis = []
    for v in vs:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def main():
    n, R, samples, seed = (int(a) for a in sys.argv[1:5])
    rng = random.Random(seed)
    full = (1 << n) - 1
    worst = {}
    used = 0
    for _ in range(samples):
        vecs = [1 << i for i in range(R)] + [rng.randrange(1, 1 << R) for _ in range(n - R)]
        rk = [0] * (1 << n)
        for s in range(1, 1 << n):
            low = s & -s
            rk[s] = rank([vecs[i] for i in range(n) if s >> i & 1]) if s != low else 1
        found = {}

        def grow(F, singles, pairs):
            if F == full:
                found[singles] = pairs
                return
            done = set()
            for x in range(n):
                if F >> x & 1:
                    continue
                G = F
                for z in range(n):
                    if not F >> z & 1 and rk[F | 1 << x | 1 << z] == rk[F] + 1:
                        G |= 1 << z
                blk = G & ~F
                if blk in done or bin(blk).count("1") > 2:
                    continue
                done.add(blk)
                if blk & (blk - 1):
                    grow(G, singles, pairs | {blk})
                else:
                    grow(G, singles | blk, pairs)

        grow(0, 0, frozenset())
        if len(found) < 2:
            continue
        used += 1
        items = list(found.items())
        for i, (u, p) in enumerate(items):
            for u2, p2 in items[:i]:
                d = bin(u ^ u2).count("1")
                diff = len(p - p2)
                if diff > worst.get(d, (-1,))[0]:
                    worst[d] = (diff, vecs, u, u2)
    print("n = %d, rank %d, pairs per order %d, matroids with two or more single sets: %d"
          % (n, R, n - R, used))
    for d in sorted(worst):
        print("  distance %2d between single sets: up to %d pairs differ" % (d, worst[d][0]))
    if 2 in worst:
        print("  witness at distance 2:", worst[2][1:])


if __name__ == "__main__":
    main()
