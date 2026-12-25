"""As check_scales.py, but with an adversarially tight order.

Start from a random order, compute the optimum B*, then move every
non-basis label x to just after the heaviest element of its
fundamental circuit in B*. B* stays optimal and every loser sits at
rank distance about one from its exchange partner, so no coarse
partition of the order separates them.
Usage: check_tight.py SEED N
"""
import random
import sys

from check_improving import fundamental, greedy, stats


def tighten(cols, order):
    pos = {e: p for p, e in enumerate(order)}
    opt = greedy(cols, order)
    fc = fundamental(cols, opt)
    key = {b: (pos[b], 0, 0) for b in opt}
    for x, supp in fc.items():
        y = max(supp, key=pos.get) if supp else None
        key[x] = (pos[y], 1, pos[x]) if y is not None else (-1, 0, pos[x])
    new = sorted(range(len(cols)), key=key.get)
    assert set(greedy(cols, new)) == set(opt)
    return new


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
        order = tighten(cols, order)
        pos = {e: p for p, e in enumerate(order)}
        row = []
        for c in (1, 2, 4, 8, 16, 32, 64):
            ref = sorted(range(n), key=lambda e: (pos[e] * c // n, e))
            edges, touched = stats(cols, greedy(cols, ref), pos)
            row.append(f"{touched / n:.2f}")
        print(f"n={n} w={w:4d}  tight order, touched/n for "
              f"c=1,2,4,...,64: " + " ".join(row))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1,
         int(sys.argv[2]) if len(sys.argv) > 2 else 800)
