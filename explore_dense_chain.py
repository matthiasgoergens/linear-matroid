"""Greedy densest chain of flats, to test FRESH_EYES.md section 17.

    nice uv run --no-project python explore_dense_chain.py [n ...]

From the empty flat, repeatedly add the label whose closure gains most
(ties at random).  Reports, at ranks R/4, R/2, 3R/4, R - 8 and R - 2, how many
labels the flat holds beyond its rank, as a fraction of the n - R losers.
An interleaved order needs that fraction to track rank/R.
"""
import random
import sys

from explore_cell_peel import Rref, chains
from explore_sample_basis import families


def chain_profile(vecs, rng):
    left = dict(vecs)
    r = Rref()
    prof = []  # labels in the flat after each rank
    inside = 0
    while left:
        red = {e: r.reduce(v) for e, v in left.items()}
        for e in [e for e, v in red.items() if not v]:
            inside += 1
            del left[e], red[e]
        if not left:
            break
        count = {}
        for v in red.values():
            count[v] = count.get(v, 0) + 1
        best = max(count.values())
        v = rng.choice([v for v, c in count.items() if c == best])
        r.insert(v)
        for e in [e for e, w in red.items() if w == v]:
            inside += 1
            del left[e]
        prof.append(inside)
    return prof


def main():
    for n in [int(a) for a in sys.argv[1:]] or [128, 512]:
        print("n = %d" % n)
        fams = list(families(n, random.Random(1000 + n))) + list(chains(n, random.Random(n)))
        seen = set()
        for name, vecs, _ in fams:
            key = name.split(",")[0]
            if key in seen:
                continue
            seen.add(key)
            prof = chain_profile(vecs, random.Random(3))
            R = len(prof)
            losers = len(vecs) - R
            marks = [R // 4, R // 2, 3 * R // 4, R - 8, R - 2]
            print("  %-22s rank %4d  excess/losers at R/4 %.2f  R/2 %.2f  3R/4 %.2f  R-8 %.2f  R-2 %.2f"
                  % ((key, R) + tuple((prof[i - 1] - i) / max(1, losers) for i in marks)),
                  flush=True)


if __name__ == "__main__":
    main()
