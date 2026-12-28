#!/usr/bin/env python3
"""Independent check of one level of Codex's four-corner repair.

Written from the text of SQUARE_REPAIR.md only, without looking at
check_square_repair.py, as a second pair of eyes on the reduction from
prediction to exact optimisation.

For a matroid with true optimum G and a noisy prediction B (each
membership bit of G flipped with probability DELTA), sample rows S of B
and outsiders T of X = E - B at rate P and form the four corners

    F0 = F(S,T)   F1 = F(B,T)
    F2 = F(S,X)   F3 = F(B,X) = G

where F(A,C) is the minimum basis on A + C after contracting B - A.
The corners are computed by plain greedy.  The script then applies the
two filters exactly as described (restore outsiders, release rows) and

  * asserts that every label a filter fixes has that status in the
    corner it is fixed for;
  * reports the number of live labels left to the four recursive calls,
    against the two claimed expectations: 2 P n + 2 k / P for one
    prediction, and (2 P + (2 / P - 2) k / n) n for fresh predictions,
    with k = |B xor G|.

Usage: check_square_independent.py [n ...]   (env DELTA, P, TRIALS)
"""
import os
import random
import sys

from explore_cell_peel import chains
from explore_sample_basis import families

DELTA = float(os.environ.get("DELTA", "0.08"))
P = float(os.environ.get("P", str(2 / 7)))
TRIALS = int(os.environ.get("TRIALS", "20"))


def reduce(v, piv):
    while v:
        h = v.bit_length() - 1
        if h not in piv:
            return v
        v ^= piv[h]
    return 0


def insert(v, piv):
    v = reduce(v, piv)
    if v:
        piv[v.bit_length() - 1] = v
    return v


def echelon(vs):
    piv = {}
    for v in vs:
        insert(v, piv)
    return piv


def corner(vecs, rank, contracted, ground):
    """Greedy optimum on ground after contracting the given labels."""
    piv = echelon(vecs[e] for e in contracted)
    win = set()
    for e in sorted(ground, key=rank.get):
        if insert(vecs[e], piv):
            win.add(e)
    return win


def restore(vecs, rank, contracted, upper_answer, lower_ground):
    """Labels of the lower ground spanned by strictly cheaper upper winners."""
    piv = echelon(vecs[e] for e in contracted)
    lost = set()
    ups = sorted(upper_answer, key=rank.get)
    i = 0
    for x in sorted(lower_ground, key=rank.get):
        while i < len(ups) and rank[ups[i]] < rank[x]:
            insert(vecs[ups[i]], piv)
            i += 1
        if not reduce(vecs[x], piv):
            lost.add(x)
    return lost


def release(vecs, rank, right_ground, left_ground, left_answer, rows):
    """Rows certain to win on the right: not spanned by the right ground
    minus themselves minus the more expensive losers of the left."""
    left_losers = left_ground - left_answer
    won = set()
    for b in rows:
        rest = [e for e in right_ground
                if e != b and not (e in left_losers and rank[e] > rank[b])]
        if reduce(vecs[b], echelon(vecs[e] for e in rest)):
            won.add(b)
    return won


def trial(vecs, order, rng):
    E = set(vecs)
    rank = {e: i for i, e in enumerate(order)}
    G = corner(vecs, rank, (), E)
    B = {e for e in E if (e in G) != (rng.random() < DELTA)}
    X = E - B
    k = len(B ^ G)
    S = {e for e in B if rng.random() < P}
    T = {e for e in X if rng.random() < P}
    F0 = corner(vecs, rank, B - S, S | T)
    F1 = corner(vecs, rank, (), B | T)
    F2 = corner(vecs, rank, B - S, S | X)
    F3 = G
    live = len(S) + len(T)

    # corner 1 from corner 0: release rows with outsiders T fixed
    won = release(vecs, rank, B | T, S | T, F0, B)
    assert won <= F1
    old = F0 & T
    assert old <= F1
    live += len(B - won) + len(T - old)

    # corner 2 from corner 0: restore outsiders with rows S fixed
    lost = restore(vecs, rank, B - S, F0, S | X)
    assert not (lost & F2)
    dead = S - F0
    assert not (dead & F2)
    live += len((S | X) - lost - dead)

    # corner 3 from corner 1 (restore outsiders) and corner 2 (release rows)
    lost = restore(vecs, rank, (), F1, B | X) | (B - F1)
    assert not (lost & F3)
    won = release(vecs, rank, B | X, S | X, F2, B) | (F2 & X)
    assert won <= F3
    assert not (won & lost)
    live += len(E - lost - won)
    return live, k, len(E)


def main():
    sizes = [int(a) for a in sys.argv[1:]] or [128]
    print("delta %.3f, sample rate %.3f, %d trials each" % (DELTA, P, TRIALS))
    for n in sizes:
        fams = list(families(n, random.Random(1000 + n))) + list(chains(n, random.Random(n)))
        for name, vecs, order in fams:
            vecs = {e: v for e, v in vecs.items() if v}
            order = [e for e in order if e in vecs]
            rng = random.Random(5)
            tot = bound = fresh = 0.0
            for _ in range(TRIALS):
                live, k, m = trial(vecs, order, rng)
                tot += live / m
                bound += (2 * P * m + 2 * k / P) / m
                fresh += 2 * P + (2 / P - 2) * k / m
            print("  n=%d %-44s live children %.3f n   bounds %.3f n (single), %.3f n (fresh)"
                  % (n, name[:44], tot / TRIALS, bound / TRIALS, fresh / TRIALS), flush=True)


if __name__ == "__main__":
    main()
