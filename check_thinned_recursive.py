#!/usr/bin/env python3
"""End-to-end run of Codex's thinned repair with a noisy oracle predictor.

check_thinned_independent.py tests one round.  This runs the whole
recursion of THINNED_SQUARE.md: every requested solve draws a fresh
prediction (the true optimum of that minor with each bit flipped with
probability DELTA), runs rounds with the inherited prediction until the
residual is empty, and solves its three requests per round recursively.
Minors of at most LEAF labels are solved by greedy.

It asserts the final answer equals greedy on the original matroid and
reports the total volume (sum of the ground sizes of all solves, which is
what the set-extrema scans cost) per label.  The theorem predicts a
volume linear in n with a constant depending on DELTA < 5/32.

Usage: check_thinned_recursive.py [n ...]   (env DELTA, LEAF, SEED)
"""
import os
import random
import sys

from explore_cell_peel import chains
from explore_sample_basis import families

DELTA = float(os.environ.get("DELTA", "0.10"))
LEAF = int(os.environ.get("LEAF", "12"))
sys.setrecursionlimit(100000)


def lead_reduce(v, piv):
    while v:
        h = v.bit_length() - 1
        if h not in piv:
            return v
        v ^= piv[h]
    return 0


def echelon(vs):
    piv = {}
    for v in vs:
        v = lead_reduce(v, piv)
        if v:
            piv[v.bit_length() - 1] = v
    return piv


def minor(vecs, contract, keep):
    """Vectors of the labels in keep after contracting the given labels."""
    piv = echelon(vecs[e] for e in contract)
    heads = sorted(piv, reverse=True)
    out = {}
    for e in keep:
        v = vecs[e]
        for h in heads:
            if v >> h & 1:
                v ^= piv[h]
        out[e] = v
    return out


def greedy(vecs, rank):
    piv = {}
    win = set()
    for e in sorted(vecs, key=rank.get):
        v = lead_reduce(vecs[e], piv)
        if v:
            piv[v.bit_length() - 1] = v
            win.add(e)
    return win


def restore(vecs, rank, upper_answer, candidates):
    piv = {}
    lost = set()
    ups = sorted(upper_answer, key=rank.get)
    i = 0
    for x in sorted(candidates, key=rank.get):
        while i < len(ups) and rank[ups[i]] < rank[x]:
            v = lead_reduce(vecs[ups[i]], piv)
            if v:
                piv[v.bit_length() - 1] = v
            i += 1
        if not lead_reduce(vecs[x], piv):
            lost.add(x)
    return lost


def release(vecs, rank, left_losers, rows):
    won = set()
    for b in rows:
        rest = [v for e, v in vecs.items()
                if e != b and not (e in left_losers and rank[e] > rank[b])]
        if lead_reduce(vecs[b], echelon(rest)):
            won.add(b)
    return won


class Run:
    def __init__(self, rank, rng):
        self.rank, self.rng, self.volume, self.calls = rank, rng, 0, 0

    def solve(self, vecs):
        vecs = {e: v for e, v in vecs.items() if v}      # loops lose for free
        self.volume += len(vecs)
        self.calls += 1
        if len(vecs) <= LEAF:
            return greedy(vecs, self.rank)
        truth = greedy(vecs, self.rank)                   # oracle only
        B = {e for e in vecs if (e in truth) != (self.rng.random() < DELTA)}
        answer = set()
        while vecs:
            fixed_win, fixed_lose = self.round(vecs, B & set(vecs))
            answer |= fixed_win
            rest = set(vecs) - fixed_win - fixed_lose
            vecs = {e: v for e, v in minor(vecs, fixed_win, rest).items()}
            lose = {e for e, v in vecs.items() if not v}
            vecs = {e: v for e, v in vecs.items() if v}
            if len(vecs) <= LEAF:
                self.volume += len(vecs)
                answer |= greedy(vecs, self.rank)
                break
            self.volume += len(vecs)
        assert answer == truth
        return answer

    def round(self, vecs, B):
        rank, rng = self.rank, self.rng
        E = set(vecs)
        X = E - B
        S = {e for e in B if rng.random() < 1 / 3}
        T = {e for e in X if rng.random() < 1 / 3}
        F0 = self.solve(minor(vecs, B - S, S | T))
        W, U = T & F0, S - F0

        right = {e: vecs[e] for e in B | T}
        won1 = release(right, rank, (S | T) - F0, B)
        T2 = W | {e for e in T - W if rng.random() < 1 / 3}
        F1 = self.solve(minor(vecs, won1 | W, (B - won1) | (T2 - W))) | won1 | W

        low = minor(vecs, B - S, S | X)
        lost2 = restore(low, rank, F0, X)
        S2 = U | {e for e in S - U if rng.random() < 1 / 3}
        F2 = self.solve(minor(vecs, B - S2, (S2 - U) | (X - lost2)))

        lostX = restore(vecs, rank, F1, X)
        wonB = release(vecs, rank, (S2 | X) - F2, B)
        return wonB | (F2 & X), lostX | (B - F1)


def main():
    sizes = [int(a) for a in sys.argv[1:]] or [64, 128]
    seed = int(os.environ.get("SEED", "1"))
    print("delta %.2f, leaf %d" % (DELTA, LEAF))
    for n in sizes:
        fams = list(families(n, random.Random(1000 + n))) + list(chains(n, random.Random(n)))
        for name, vecs, order in fams:
            vecs = {e: v for e, v in vecs.items() if v}
            order = [e for e in order if e in vecs]
            rank = {e: i for i, e in enumerate(order)}
            run = Run(rank, random.Random(seed))
            got = run.solve(vecs)
            assert got == greedy(vecs, rank)
            print("  n=%d %-44s volume %.2f per label in %d solves"
                  % (n, name[:44], run.volume / len(vecs), run.calls), flush=True)


if __name__ == "__main__":
    main()
