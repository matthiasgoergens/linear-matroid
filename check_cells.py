"""Fraction of labels left undecided by quantile cells plus exchange
certificates, on balanced random binary matroids.

Split the true order into c equal cells (c - 1 pivots, about n log2 c
comparisons). Take the greedy basis B for "cell index, then label ID".
A basis element with no cheaper exchange partner is a certain winner; a
non-basis element with no heavier exchange partner is a certain loser.
The other labels are "touched". Usage: check_cells.py SEED
"""
import random
import sys

from check_improving import greedy, stats


def main(seed):
    rng = random.Random(seed)
    for n in (400, 800, 1600):
        r = n // 2
        cols = [rng.getrandbits(r) or 1 for _ in range(n)]
        order = list(range(n))
        rng.shuffle(order)
        w = {e: p for p, e in enumerate(order)}
        row = []
        for c in (1, 2, 4, 8, 16, 32):
            ref = sorted(range(n), key=lambda e: (w[e] * c // n, e))
            edges, touched = stats(cols, greedy(cols, ref), w)
            row.append(f"c={c}: {touched / n:.3f} ({edges / n:.2f})")
        print(f"n={n}  touched/n (|H|/n)  " + "  ".join(row))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
