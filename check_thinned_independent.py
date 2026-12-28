#!/usr/bin/env python3
"""Independent check of one round of Codex's thinned repair.

Written from the text of THINNED_SQUARE.md only.  For a fixed matroid,
order and prediction B it repeats the random round many times and checks

  * every fixing: rows contracted and outsiders deleted before the two
    thinned requests, and the final filters, against plain greedy;
  * certified mistakes (rows losing F1, outsiders winning F2) are real
    mistakes of B and survive the final filters;
  * z <= h on every trial;
  * the expectations  E P <= (4n + 24 E i)/9,  E V = 9 E z - 6 E i,
    9 E P + 4 E m <= 4n + 32 E h  and  E m <= 8 E h  (by Monte Carlo).

Predictions tried: the optimum with random bit flips at rate DELTA, the
cheapest-rank labels, and the complement of the optimum on a random
DELTA fraction plus dependent extra labels.

Usage: check_thinned_independent.py [n ...]   (env DELTA, TRIALS)
"""
import os
import random
import sys

from check_square_independent import corner, release, restore
from explore_cell_peel import chains
from explore_sample_basis import families

DELTA = float(os.environ.get("DELTA", "0.15"))
TRIALS = int(os.environ.get("TRIALS", "60"))


def one_round(vecs, rank, G, B, rng):
    E = set(vecs)
    X = E - B
    S = {e for e in B if rng.random() < 1 / 3}
    T = {e for e in X if rng.random() < 1 / 3}
    F0 = corner(vecs, rank, B - S, S | T)
    W = T & F0
    U = S - F0
    i = len(W) + len(U)

    won1 = release(vecs, rank, B | T, S | T, F0, B)
    T2 = W | {e for e in T - W if rng.random() < 1 / 3}
    F1 = corner(vecs, rank, (), B | T2)
    assert won1 <= F1 and W <= F1

    lost2 = restore(vecs, rank, B - S, F0, S | X) & X
    S2 = U | {e for e in S - U if rng.random() < 1 / 3}
    F2 = corner(vecs, rank, B - S2, S2 | X)
    assert not (lost2 & F2) and not (U & F2)

    P = len(S) + len(T) + len(B - won1) + len(T2 - W) + len(X - lost2) + len(S2 - U)

    lostX = restore(vecs, rank, (), F1, B | X) & X
    wonB = release(vecs, rank, E, S2 | X, F2, B)
    assert not (lostX & G) and wonB <= G
    V = len(X - lostX) + len(B - wonB)

    z = len(F1 & T2) + len(S2 - F2)
    bad_rows = B - F1
    bad_out = F2 & X
    assert not (bad_rows & G) and bad_out <= G
    assert not (bad_rows & wonB) and not (bad_out & lostX)
    h = len(bad_rows) + len(bad_out)
    assert z <= h, (z, h)
    return P, i, V, z, h


def predictions(vecs, order, G, rng):
    E = list(vecs)
    yield "random flips", {e for e in E if (e in G) != (rng.random() < DELTA)}
    yield "cheapest rank-many", set(order[:len(G)])
    flip = {e for e in E if rng.random() < DELTA}
    yield "flips plus all labels of one block", (G ^ flip) | set(order[len(E) // 2:len(E) // 2 + len(E) // 16])


def main():
    sizes = [int(a) for a in sys.argv[1:]] or [96]
    print("delta %.2f, %d rounds per case" % (DELTA, TRIALS))
    for n in sizes:
        fams = list(families(n, random.Random(1000 + n))) + list(chains(n, random.Random(n)))
        for name, vecs, order in fams:
            vecs = {e: v for e, v in vecs.items() if v}
            order = [e for e in order if e in vecs]
            rank = {e: i for i, e in enumerate(order)}
            G = corner(vecs, rank, (), set(vecs))
            m_ = len(vecs)
            for pname, B in predictions(vecs, order, G, random.Random(3)):
                rng = random.Random(11)
                tot = [0.0] * 5
                for _ in range(TRIALS):
                    out = one_round(vecs, rank, G, B, rng)
                    tot = [a + b / TRIALS for a, b in zip(tot, out)]
                P, i, V, z, h = tot
                m = V - h
                print("  %-30s %-34s k/n %.2f  P/n %.3f <= %.3f   V %.1f vs 9z-6i %.1f   "
                      "9P+4m %.0f <= %.0f   m %.1f <= 8h %.1f"
                      % (name[:30], pname, len(B ^ G) / m_, P / m_, (4 * m_ + 24 * i) / 9 / m_,
                         V, 9 * z - 6 * i, 9 * P + 4 * m, 4 * m_ + 32 * h, m, 8 * h), flush=True)


if __name__ == "__main__":
    main()
