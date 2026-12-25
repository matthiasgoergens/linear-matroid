"""Aggregate cut loads of CUT_LOAD.md after quantile-pivot preparation.

Reference basis B: greedy for "cell of the true order (c equal cells),
then a random tie-break". Hierarchy: balanced binary tree over the
labels sorted by the same key, so it uses nothing beyond the cells.
For each subtree U, with X = E - B:

  s1(U): contract B - U, delete X in U, run greedy in the true order on
         (B in U) + (X - U); count winners in X - U.
  s2(U): contract B in U, delete X - U, run greedy in the true order on
         (X in U) + (B - U); count losers in B - U.

Load s(U) = s1 + s2. Reported: sum of s(U), sum of s(U)^2, each over n,
together with |H|/n for the improving graph at B.
Usage: check_cut_load.py SEED N
"""
import random
import sys

from check_improving import stats
from check_tight import tighten


def scan(cols, seed, free):
    """Greedy over `free` after contracting `seed`. Returns set of winners."""
    basis = []

    def reduce(v):
        for piv, vec in basis:
            if v >> piv & 1:
                v ^= vec
        return v

    for e in seed:
        v = reduce(cols[e])
        if v:
            basis.append((v.bit_length() - 1, v))
    won = set()
    for e in free:
        v = reduce(cols[e])
        if v:
            basis.append((v.bit_length() - 1, v))
            won.add(e)
    return won


def loads(cols, pos, leaves, B):
    n = len(cols)
    inB = set(B)
    total, squares, worst = 0, 0, 0

    def rec(lo, hi):
        nonlocal total, squares, worst
        U = set(leaves[lo:hi])
        bu = [e for e in U if e in inB]
        xu = [e for e in U if e not in inB]
        bo = [e for e in range(n) if e in inB and e not in U]
        xo = [e for e in range(n) if e not in inB and e not in U]
        w1 = scan(cols, bo, sorted(bu + xo, key=pos.get))
        s1 = sum(1 for e in xo if e in w1)
        w2 = scan(cols, bu, sorted(xu + bo, key=pos.get))
        s2 = sum(1 for e in bo if e not in w2)
        s = s1 + s2
        total += s
        squares += s * s
        worst = max(worst, s)
        if hi - lo > 1:
            mid = (lo + hi) // 2
            rec(lo, mid)
            rec(mid, hi)

    rec(0, n)
    return total, squares, worst


def family(name, n, rng):
    r = n // 2
    if name == "dense":
        return [rng.getrandbits(r) or 1 for _ in range(n)]
    if name == "graph":
        return [sum(1 << i for i in rng.sample(range(r), 2)) for _ in range(n)]
    s = int(name[4:])
    cols = []
    for j in range(n):
        lo = max(0, j // 2 - s // 2)
        hi = min(r, j // 2 + s // 2 + 1)
        v = 0
        while v == 0:
            v = rng.getrandbits(hi - lo) << lo
        cols.append(v)
    return cols


def main(seed, n):
    rng = random.Random(seed)
    for name in ("dense", "graph", "band16"):
        cols = family(name, n, rng)
        for kind in ("random", "tight", "band"):
            if kind == "band" and not name.startswith("band"):
                continue
            order = list(range(n))
            if kind != "band":
                rng.shuffle(order)
            if kind == "tight":
                order = tighten(cols, order)
            pos = {e: p for p, e in enumerate(order)}
            ids = list(range(n))
            rng.shuffle(ids)
            tie = {e: i for i, e in enumerate(ids)}
            for c in (1, 4, 16, 64):
                leaves = sorted(range(n),
                                key=lambda e: (pos[e] * c // n, tie[e]))
                basis, B = [], []
                for e in leaves:
                    v = cols[e]
                    for piv, vec in basis:
                        if v >> piv & 1:
                            v ^= vec
                    if v:
                        basis.append((v.bit_length() - 1, v))
                        B.append(e)
                edges, touched = stats(cols, B, pos)
                total, squares, worst = loads(cols, pos, leaves, B)
                print(f"n={n} {name:7s} {kind:6s} c={c:3d}: |H|/n={edges / n:6.2f} "
                      f"touched={touched / n:.2f} sum s/n={total / n:6.2f} "
                      f"sum s^2/n={squares / n:8.2f} max s={worst}")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1,
         int(sys.argv[2]) if len(sys.argv) > 2 else 256)
