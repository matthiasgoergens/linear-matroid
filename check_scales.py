"""Which balanced binary matroids stay undecided at many scales?

Columns are random binary vectors of length r = n/2 with exactly w ones
(w = 2 is a random multigraph with n edges on r vertices; large w
approaches the dense random matroid). The order is uniformly random.
For c equal cells of the true order and B the greedy basis for "cell,
then ID", report the fraction of labels with an improving exchange
(the labels pivot-plus-exchange certificates leave undecided).
Usage: check_scales.py SEED N
"""
import random
import sys

from check_improving import greedy, stats


def main(seed, n):
    rng = random.Random(seed)
    r = n // 2
    for w in (2, 3, 4, 8, 32, r // 2):
        cols = []
        for _ in range(n):
            v = 0
            for i in rng.sample(range(r), w):
                v |= 1 << i
            cols.append(v)
        order = list(range(n))
        rng.shuffle(order)
        pos = {e: p for p, e in enumerate(order)}
        rank = len(greedy(cols, order))
        row = []
        for c in (1, 2, 4, 8, 16, 32, 64):
            ref = sorted(range(n), key=lambda e: (pos[e] * c // n, e))
            edges, touched = stats(cols, greedy(cols, ref), pos)
            row.append(f"{touched / n:.2f}")
        print(f"n={n} w={w:4d} rank={rank:4d}  touched/n for "
              f"c=1,2,4,...,64: " + " ".join(row))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1,
         int(sys.argv[2]) if len(sys.argv) > 2 else 800)
