#!/usr/bin/env python3
"""How well do quantile buckets predict the optimum?

Codex's SQUARE_REPAIR.md shows that a predictor with fewer than about 8.5%
wrong membership bits, at expected linear comparison cost on every minor,
gives an expected linear algorithm.  This measures the simplest predictor:

  1. put every label in one of K quantile buckets of the true order
     (cost about n log2 K comparisons);
  2. inside each bucket, contract everything below it and predict a label
     to win when it wins under most of T random internal orders
     (no comparisons).

Reported: the fraction of labels predicted wrongly, for the standard
families and orders, the chains, random interleaved tight orders and
projected cubic graphs.

Usage: explore_bucket_predict.py [n ...]     (env KS="4,16,64", T=15)
"""
import os
import random
import sys

from explore_cell_peel import chains
from explore_projected_graph import build, interleaved
from explore_sample_basis import families, greedy

KS = [int(k) for k in os.environ.get("KS", "4,16,64").split(",")]
T = int(os.environ.get("T", "15"))


def reduce(v, piv):
    while v:
        h = v.bit_length() - 1
        if h not in piv:
            return v
        v ^= piv[h]
    return 0


def predict(vecs, order, K, rng):
    n = len(order)
    piv = {}
    guess = set()
    for i in range(K):
        bucket = order[i * n // K:(i + 1) * n // K]
        red = {e: reduce(vecs[e], piv) for e in bucket}
        wins = dict.fromkeys(bucket, 0)
        live = [e for e in bucket if red[e]]
        for _ in range(T):
            rng.shuffle(live)
            local = {}
            for e in live:
                v = reduce(red[e], local)
                if v:
                    local[v.bit_length() - 1] = v
                    wins[e] += 1
        guess |= {e for e in bucket if 2 * wins[e] > T}
        for e in bucket:
            v = reduce(vecs[e], piv)
            if v:
                piv[v.bit_length() - 1] = v
    return guess


def cases(n):
    for name, vecs, order in list(families(n, random.Random(1000 + n))) + list(chains(n, random.Random(n))):
        vecs = {e: v for e, v in vecs.items() if v}
        order = [e for e in order if e in vecs]
        yield name, vecs, order
    seen = set()
    for name, vecs, _ in families(n, random.Random(1000 + n)):
        key = tuple(sorted(vecs.values()))
        if key in seen:
            continue
        seen.add(key)
        vecs = {e: v for e, v in vecs.items() if v}
        order, _ = interleaved(vecs, random.Random(7))
        yield name.split(",")[0] + ", sampled interleaved", vecs, order
    V = 2 * n // 3
    V += V % 2
    vecs = build(V, 3 * V.bit_length(), random.Random(V))
    rand = list(vecs)
    random.Random(3).shuffle(rand)
    yield "projected cubic graph, random order", vecs, rand
    order, _ = interleaved(vecs, random.Random(7))
    yield "projected cubic graph, interleaved", vecs, order


def main():
    sizes = [int(a) for a in sys.argv[1:]] or [128, 512]
    for n in sizes:
        print("n = %d; wrong fraction at K = %s buckets" % (n, KS))
        for name, vecs, order in cases(n):
            rank = {e: i for i, e in enumerate(order)}
            want = set(greedy(vecs, rank))
            out = []
            for K in KS:
                guess = predict(vecs, order, K, random.Random(K))
                out.append("%.3f" % (len(guess ^ want) / len(vecs)))
            print("  %-44s %s" % (name[:44], "  ".join(out)), flush=True)


if __name__ == "__main__":
    main()
