#!/usr/bin/env python3
"""Independent check of Codex's PREFIX_REPAIR update on random binary matroids.

Written from the note alone, without reading scripts/check_prefix_repair.py.
Labels are numbered in increasing weight, so label i is the i-th cheapest.
For a random binary matroid, and a random starting basis, repeat:

  * every basis label b nominates the cheapest label of its fundamental
    cocircuit; for each distinct nominee the heaviest nominator is swapped
    for it, all swaps at once, using the old rows;
  * an outsider that is the heaviest label of its own fundamental circuit
    is deleted, and every distinct nominee is contracted.

Checked each round: the swapped set is a basis, nominees are true winners,
deleted labels are true losers, every positive prefix deficit drops by at
least one and zeros stay zero, and the number of surviving labels is at
most twice the number of positive deficits before the round.  At the end
the fixed winners are the greedy optimum and the total size of all rounds
is at most n + 2A + (one final check).

Usage: check_prefix_repair_independent.py [n] [samples] [seed]
"""
import random
import sys


def rank(vecs):
    ech = []
    for v in vecs:
        for b in ech:
            v = min(v, v ^ b)
        if v:
            ech.append(v)
    return len(ech)


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    samples = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    worst_ratio = 0.0
    most_rounds = 0
    area_seen = 0
    for _ in range(samples):
        R = rng.randrange(2, n - 1)
        vec = [1 << i for i in range(R)] + [rng.randrange(1 << R) for _ in range(n - R)]
        rng.shuffle(vec)
        # greedy optimum
        G = []
        for x in range(n):
            if rank([vec[g] for g in G] + [vec[x]]) > len(G):
                G.append(x)
        assert len(G) == R
        # random starting basis
        order = list(range(n))
        rng.shuffle(order)
        B = []
        for x in order:
            if rank([vec[g] for g in B] + [vec[x]]) > len(B):
                B.append(x)
        wins = [0] * (n + 1)
        for i in range(n):
            wins[i + 1] = wins[i] + (i in G)

        def deficits(full):
            out, seen = [], 0
            for i in range(n):
                seen += i in full
                out.append(wins[i + 1] - seen)
            return out

        fixed = set()        # contracted winners
        gone = set()         # deleted losers
        cur = set(B)         # current basis of the minor
        d = deficits(cur | fixed)
        area = sum(d)
        area_seen = max(area_seen, area)
        assert min(d) >= 0
        total = 0
        rounds = 0
        while True:
            alive = [x for x in range(n) if x not in fixed and x not in gone]
            total += len(alive)
            base = [vec[x] for x in fixed]
            outs = [x for x in alive if x not in cur]
            circuit = {}
            for x in outs:
                circuit[x] = [b for b in cur
                              if rank(base + [vec[c] for c in cur if c != b] + [vec[x]])
                              == len(fixed) + len(cur)]
            nominee = {}
            for b in cur:
                row = [b] + [x for x in outs if b in circuit[x]]
                nominee[b] = min(row)
            if all(nominee[b] == b for b in cur):
                assert sorted(cur | fixed) == G
                break
            rounds += 1
            groups = {}
            for b, x in nominee.items():
                groups.setdefault(x, []).append(b)
            new = set(cur)
            for x, bs in groups.items():
                new.discard(max(bs))
                new.add(x)
            assert rank(base + [vec[c] for c in new]) == len(fixed) + len(cur), "not a basis"
            losers = {x for x in outs if all(b < x for b in circuit[x])}
            assert not losers & set(groups)
            assert all(x in G for x in groups), "nominee is not a winner"
            assert not any(x in G for x in losers), "deleted a winner"
            positive = sum(1 for v in d if v > 0)
            fixed |= set(groups)
            gone |= losers
            cur = new - fixed
            nd = deficits(cur | fixed)
            for old, now in zip(d, nd):
                assert now <= max(0, old - 1), (old, now)
            d = nd
            left = n - len(fixed) - len(gone)
            assert left <= 2 * positive, (left, positive)
        most_rounds = max(most_rounds, rounds)
        assert total <= 2 * n + 2 * area, (total, n, area)
        worst_ratio = max(worst_ratio, total / (n + 2 * area) if area else 0)
    print("n=%d: %d instances pass, most rounds %d, largest area %d, "
          "largest total size / (n + 2A) = %.2f"
          % (n, samples, most_rounds, area_seen, worst_ratio))


if __name__ == "__main__":
    main()
