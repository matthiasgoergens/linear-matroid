#!/usr/bin/env python3
"""Independent check of the interleaving bound in Codex's PACKED_FUTURE.

Claim: partition the labels into blocks and let K be the largest
connectivity r(S) + r(E - S) - r(E) over unions S of blocks.  Any two
strict orders that agree inside every block have minimum bases G, H with
|G - H| <= 2K.

Codex's own script covers five labels.  Here: random binary matroids on
n labels, random partitions, and many pairs of interleavings (random ones
plus block concatenations in random block orders, which are the extreme
cases in the note).  Reports the largest |G - H| / K seen.

Usage: check_interleaving_independent.py [n] [matroids] [seed]
"""
import itertools
import random
import sys


def rank(vecs):
    ech = []
    for v in vecs:
        for b in ech:
            v = min(v, v ^ b)
        if v:
            ech.append(v)
            ech.sort(reverse=True)
    return len(ech)


def greedy(vec, order):
    ech, out = [], set()
    for x in order:
        v = vec[x]
        for b in ech:
            v = min(v, v ^ b)
        if v:
            ech.append(v)
            ech.sort(reverse=True)
            out.add(x)
    return out


def interleave(lists, rng):
    pos = [0] * len(lists)
    out = []
    left = sum(len(seq) for seq in lists)
    while left:
        pick = rng.randrange(left)
        for i, seq in enumerate(lists):
            rest = len(seq) - pos[i]
            if pick < rest:
                out.append(seq[pos[i]])
                pos[i] += 1
                break
            pick -= rest
        left -= 1
    return out


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    pairs = 0
    worst = 0.0
    tight = 0
    zero_ok = 0
    for _ in range(count):
        R = rng.randrange(2, n - 1)
        style = rng.randrange(3)
        if style == 0:
            vec = [1 << i for i in range(R)] + [rng.randrange(1, 1 << R) for _ in range(n - R)]
        elif style == 1:      # sparse columns
            vec = [1 << i for i in range(R)]
            for _ in range(n - R):
                vec.append(sum(1 << i for i in rng.sample(range(R), min(R, 2))))
        else:                 # many parallel pairs
            vec = [1 << i for i in range(R)]
            for _ in range(n - R):
                vec.append(rng.choice(vec[:R]) if rng.random() < 0.7 else rng.randrange(1, 1 << R))
        rng.shuffle(vec)
        blocks_n = rng.randrange(2, 5)
        owner = [rng.randrange(blocks_n) for _ in range(n)]
        blocks = [[x for x in range(n) if owner[x] == b] for b in range(blocks_n)]
        blocks = [b for b in blocks if b]
        full = rank(vec)
        K = 0
        for mask in range(1, 1 << len(blocks)):
            S = [x for i, b in enumerate(blocks) if mask >> i & 1 for x in b]
            T = [x for i, b in enumerate(blocks) if not mask >> i & 1 for x in b]
            K = max(K, rank([vec[x] for x in S]) + rank([vec[x] for x in T]) - full)
        inside = [rng.sample(b, len(b)) for b in blocks]
        orders = [interleave(inside, rng) for _ in range(6)]
        for perm in itertools.permutations(range(len(blocks))):
            orders.append([x for i in perm for x in inside[i]])
        answers = [greedy(vec, o) for o in orders]
        for g, h in itertools.combinations(answers, 2):
            diff = len(g - h)
            pairs += 1
            assert diff <= 2 * K, (diff, K, vec, blocks)
            if K:
                worst = max(worst, diff / K)
                tight += diff == 2 * K
            else:
                zero_ok += 1
    print("n=%d: %d matroids, %d order pairs, bound holds; largest |G-H|/K = %.2f, "
          "%d pairs attain 2K, %d pairs at K = 0" % (n, count, pairs, worst, tight, zero_ok))


if __name__ == "__main__":
    main()
