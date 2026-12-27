"""Rounds of short circuits and cocircuits, each priced as one set-maxima call.

    nice uv run --no-project python explore_circuit_rounds.py [n ...]

A round takes, for every remaining label, the shortest circuit and the
shortest cocircuit through it among the fundamental ones of TRIES random
bases.  The heaviest label of each circuit loses and is deleted; the
cheapest label of each cocircuit wins and is contracted.  Finding all those
extremes is set maxima, O(remaining labels) expected comparisons whatever
the sizes, so a round is charged its number of remaining labels.  Reported:
rounds, and total charge per label.  Answers are asserted against greedy.
"""
import os
import random
import sys

from explore_cell_peel import chains
from explore_sample_basis import Ech, bits, families, greedy, project

TRIES = int(os.environ.get("TRIES", "8"))


def round_sets(vecs, rng):
    best_c, best_d = {}, {}
    items = list(vecs)
    for _ in range(TRIES):
        rng.shuffle(items)
        ech, basis = Ech(), []
        cocirc = {}
        outside = []
        for e in items:
            if ech.insert(vecs[e]) is not None:
                basis.append(e)
                cocirc[e] = [e]
            else:
                outside.append(e)
        for y in outside:
            _, combo = ech.reduce(vecs[y])
            circ = [basis[i] for i in bits(combo)] + [y]
            for b in circ[:-1]:
                cocirc[b].append(y)
            for e in circ:
                if e not in best_c or len(circ) < len(best_c[e]):
                    best_c[e] = circ
        for b, d in cocirc.items():
            for e in d:
                if e not in best_d or len(d) < len(best_d[e]):
                    best_d[e] = d
    return best_c, best_d


def run(vecs, rank, rng):
    vecs = dict(vecs)
    winners, rounds, charge = set(), 0, 0
    while vecs:
        vecs = {e: v for e, v in vecs.items() if v}  # loops lose
        if not vecs:
            break
        rounds += 1
        charge += len(vecs)
        circs, cocircs = round_sets(vecs, rng)
        lose = {max(c, key=rank.get) for c in circs.values()}
        win = {min(d, key=rank.get) for d in cocircs.values()}
        assert not (lose & win)
        winners |= win
        rest = {e: v for e, v in vecs.items() if e not in lose and e not in win}
        vecs = project(rest, [vecs[e] for e in win]) if win else rest
        if rounds > 5000:
            raise RuntimeError("no progress")
    return winners, rounds, charge


def main():
    sizes = [int(a) for a in sys.argv[1:]] or [128, 512]
    for n in sizes:
        print("n = %d, %d random bases per round" % (n, TRIES))
        fams = list(families(n, random.Random(1000 + n))) + list(chains(n, random.Random(n)))
        for name, vecs, order in fams:
            rank = {e: i for i, e in enumerate(order)}
            winners, rounds, charge = run(vecs, rank, random.Random(4))
            assert winners == set(greedy(vecs, rank)), name
            print("  %-44s rounds %4d   charge %.2f per label"
                  % (name, rounds, charge / n), flush=True)


if __name__ == "__main__":
    main()
