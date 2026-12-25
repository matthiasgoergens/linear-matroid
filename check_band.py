"""Banded random binary matroids: large girth and cogirth, small
connectivity across the band, and orders that are tight at scale s.

Column j has uniformly random entries in rows within s/2 of j/2 and
zeros elsewhere (n columns, n/2 rows, bandwidth s). The order follows
the band, shuffled inside consecutive windows of `shuffle` columns.
Report the fraction of labels with an improving exchange at the greedy
basis for "cell, then ID" with c equal cells of the true order.
Usage: check_band.py SEED N
"""
import random
import sys

from check_improving import greedy, stats


def main(seed, n):
    rng = random.Random(seed)
    r = n // 2
    for s in (n // 100, n // 32, n // 8, n):
        s = max(s, 4)
        cols = []
        for j in range(n):
            lo = max(0, j // 2 - s // 2)
            hi = min(r, j // 2 + s // 2 + 1)
            v = 0
            while v == 0:
                v = rng.getrandbits(hi - lo) << lo
            cols.append(v)
        for shuffle in (1, s):
            order = []
            for start in range(0, n, shuffle):
                block = list(range(start, min(n, start + shuffle)))
                rng.shuffle(block)
                order += block
            pos = {e: p for p, e in enumerate(order)}
            row = []
            for c in (1, 2, 4, 8, 16, 32, 64):
                ids = list(range(n))
                rng.shuffle(ids)
                tie = {e: i for i, e in enumerate(ids)}
                ref = sorted(range(n),
                             key=lambda e: (pos[e] * c // n, tie[e]))
                edges, touched = stats(cols, greedy(cols, ref), pos)
                row.append(f"{touched / n:.2f}")
            print(f"n={n} band={s:4d} shuffle={shuffle:4d}  touched/n "
                  f"c=1..64: " + " ".join(row))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1,
         int(sys.argv[2]) if len(sys.argv) > 2 else 800)
