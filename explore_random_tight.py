#!/usr/bin/env python3
"""Random interleaved tight orders of fixed matroids.

For each matroid of the usual test families, draw a few tight orders with
the greedy sampler of explore_projected_graph.py (take a parallel class of
the current contraction with at least two labels when there is one,
otherwise the single label that creates the most pairs among a few random
candidates).  Different seeds give different flags of the same matroid, so
a solver cannot predict the order.

Reports, per matroid: the block-size profile, how much the block-size
labelling b differs between two draws (the hidden data, by section 18 of
FRESH_EYES.md), and comparisons per label for the peel solver (pivot
quicksort, or the hybrid when HYBRID=1) and for circuit rounds.

Usage: explore_random_tight.py [n ...]    (env HYBRID, DRAWS)
"""
import os
import random
import sys

from explore_cell_peel import chains, solve
from explore_circuit_rounds import run
from explore_projected_graph import interleaved
from explore_sample_basis import families, greedy

DRAWS = int(os.environ.get("DRAWS", "2"))


def main():
    sizes = [int(a) for a in sys.argv[1:]] or [128, 512]
    for n in sizes:
        print("n = %d" % n)
        fams = list(families(n, random.Random(1000 + n))) + list(chains(n, random.Random(n)))
        done = set()
        for name, vecs, _ in fams:
            key = tuple(sorted(vecs.values()))
            if key in done:
                continue
            done.add(key)
            vecs = {e: v for e, v in vecs.items() if v}
            labels = []
            for d in range(DRAWS):
                order, sizes_ = interleaved(vecs, random.Random(100 * d + 7))
                b = {}
                pos = 0
                for s in sizes_:
                    for e in order[pos:pos + s]:
                        b[e] = s
                    pos += s
                labels.append(b)
                rank = {e: i for i, e in enumerate(order)}
                want = set(greedy(vecs, rank))
                stats = {"pivot": 0, "parallel": 0, "circuit": 0}
                winners = set()
                r2 = random.Random(9)
                sh = list(vecs.items())
                r2.shuffle(sh)
                solve(dict(sh), rank, r2, stats, winners)
                assert winners == want
                w2, rounds, charge = run(vecs, rank, random.Random(4))
                assert w2 == want
                ones = sum(1 for s in sizes_ if s == 1)
                twos = sum(1 for s in sizes_ if s == 2)
                diff = ""
                if d:
                    diff = "  b differs from draw 0 on %.2f of labels" % (
                        sum(1 for e in vecs if labels[0][e] != b[e]) / len(vecs))
                print("  %-34s blocks: %d single, %d pairs, %d larger (max %d)  peel %.2f  rounds %.2f%s"
                      % (name[:34], ones, twos, len(sizes_) - ones - twos, max(sizes_),
                         sum(stats.values()) / len(vecs), charge / len(vecs), diff), flush=True)


if __name__ == "__main__":
    main()
