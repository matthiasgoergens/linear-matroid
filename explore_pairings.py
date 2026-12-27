#!/usr/bin/env python3
"""Count the pairings of perfectly interleaved tight orders.

A tight order is perfectly interleaved when every block of its flag has
exactly two labels (so n = 2R).  Its pairing is the partition into blocks.
For binary matroids on n labels (parallel labels allowed) this enumerates
all such flags and reports

  * the number of distinct pairings,
  * whether the matroid has a set denser than 2 (|S| > 2 rank(S)).

Claim checked: the pairing is unique (and no set is denser than 2).

The mode "sizes" enumerates every maximal flag of flats of random binary
matroids and checks that the block partition is a function of the
labelling b(x) = size of the block containing x.

Usage: explore_pairings.py [n] [samples] [seed]
       explore_pairings.py sizes n samples seed
"""
import itertools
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


def sizes_mode(n, samples, rng):
    """Check: over all maximal flags of flats, the block partition is a
    function of the labelling b(x) = size of the block of x."""
    flags = 0
    for _ in range(samples):
        R = rng.randrange(2, n - 1)
        vecs = [rng.randrange(1, 1 << R) for _ in range(n)]
        full = (1 << n) - 1
        rk = [0] * (1 << n)
        for s in range(1, 1 << n):
            rk[s] = rank([vecs[i] for i in range(n) if s >> i & 1])
        seen = {}

        def grow(F, blocks):
            nonlocal flags
            if rk[F] == rk[full]:
                flags += 1
                b = [0] * n
                for blk in blocks:
                    for i in range(n):
                        if blk >> i & 1:
                            b[i] = bin(blk).count("1")
                part = frozenset(blocks)
                assert seen.setdefault(tuple(b), part) == part, (vecs, b)
                return
            done = set()
            for x in range(n):
                if F >> x & 1 or rk[F | 1 << x] == rk[F]:
                    continue
                G = F
                for z in range(n):
                    if rk[F | 1 << x | 1 << z] == rk[F] + 1:
                        G |= 1 << z
                if G not in done:
                    done.add(G)
                    grow(G, blocks + [G & ~F])

        loops = 0
        for z in range(n):
            if rk[1 << z] == 0:
                loops |= 1 << z
        grow(loops, [])
    print("flags checked:", flags, "- partition always determined by block sizes")


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "sizes":
        sizes_mode(int(sys.argv[2]), int(sys.argv[3]), random.Random(int(sys.argv[4])))
        return
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    samples = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    R = n // 2
    full = (1 << n) - 1
    hist = {}
    worst = (0, None)
    seen = 0
    while seen < samples:
        vecs = [rng.randrange(1, 1 << R) for _ in range(n)]
        if rank(vecs) < R:
            continue
        rk = [0] * (1 << n)
        for s in range(1, 1 << n):
            rk[s] = rank([vecs[i] for i in range(n) if s >> i & 1])
        dense = any(bin(s).count("1") > 2 * rk[s] for s in range(1, 1 << n))
        pairings = set()

        def grow(F, r, blocks):
            if F == full:
                pairings.add(frozenset(blocks))
                return
            rest = [i for i in range(n) if not F >> i & 1]
            for x, y in itertools.combinations(rest, 2):
                G = F | 1 << x | 1 << y
                if rk[F | 1 << x] != r + 1 or rk[G] != r + 1:
                    continue
                if any(rk[G | 1 << z] == r + 1 for z in rest if z != x and z != y):
                    continue
                grow(G, r + 1, blocks + [(x, y)])

        grow(0, 0, [])
        if not pairings:
            continue
        seen += 1
        k = len(pairings)
        hist[(dense, k)] = hist.get((dense, k), 0) + 1
        if not dense:
            assert k == 1, (vecs, pairings)
        if k > worst[0]:
            worst = (k, vecs)
    for key in sorted(hist):
        print("denser-than-2 set: %-5s pairings: %3d  matroids: %d" % (key[0], key[1], hist[key]))
    print("most pairings:", worst[0], "vectors:", worst[1])


if __name__ == "__main__":
    main()
