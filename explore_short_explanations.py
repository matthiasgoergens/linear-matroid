"""Explanation lengths of SHORT_RELEASE.md for cheap choices of the basis B.

    nice uv run --no-project python explore_short_explanations.py [n ...]
    nice uv run --no-project python explore_short_explanations.py hidden [n ...]

The second form uses the hidden set X = B ∩ G (contract the basis labels
that lose) instead of X = B.

SHORT_RELEASE.md (main, 71b8a7d) proves the linear bound from this
hypothesis: a basis B, found in O(q) comparisons, and a hidden X inside B of
linear size such that the winners y of M / (B - X) have explanations of
bounded average length, where

    d_y = min { |D| : D inside X, y is spanned by P_y + D },

P_y being the labels cheaper than y.  Finding B is open.  This script takes
the simplest hidden set, X = B (nothing contracted, the winners are the
optimum G), and measures d_y exactly up to 4 for several bases that cost no
or few comparisons.  A winner in B has d = 1 by itself.

Columns: fraction of winners with d = 1, 2, 3, 4 and at least 5, then a
lower bound on the mean of d (counting every long one as 5) and an upper
bound (counting it as the number of labels of its fundamental circuit in B
that are not cheaper than it).

Binary matroids only.  Sizes above 512 are slow (cubic in the rank).
"""
import random
import sys

from explore_sample_basis import Ech, bits, families, greedy


def full_reduce(v, pivots, rows):
    for p in pivots:
        if (v >> p) & 1:
            v ^= rows[p][0]
    return v


def explanation_lengths(vecs, order, basis):
    """For every winner: exact d if at most 4, else (5, upper bound)."""
    rank = {e: i for i, e in enumerate(order)}
    bset = set(basis)
    # fundamental circuits in B, for the upper bound
    bech = Ech()
    blist = []
    for b in basis:
        assert bech.insert(vecs[b]) is not None
        blist.append(b)
    prefix = Ech()
    pivots = []
    out = []
    for y in order:
        v, _ = prefix.reduce(vecs[y])
        if not v:
            continue  # loser (or loop)
        # y is a winner; quotient by the span of the cheaper labels
        rows = prefix.rows
        ry = full_reduce(vecs[y], pivots, rows)
        if y in bset:
            out.append((1, 1))
        else:
            imgs = [full_reduce(vecs[b], pivots, rows) for b in basis
                    if rank[b] > rank[y]]
            imgs = [x for x in imgs if x]
            single = set(imgs)
            d = None
            if ry in single:
                d = 1
            elif any((ry ^ x) in single for x in imgs):
                d = 2
            else:
                pairs = set()
                for i, x in enumerate(imgs):
                    for z in imgs[i + 1:]:
                        pairs.add(x ^ z)
                if any((ry ^ x) in pairs for x in imgs):
                    d = 3
                elif any((ry ^ x) in pairs for x in pairs):
                    d = 4
            _, combo = bech.reduce(vecs[y])
            upper = sum(1 for i in bits(combo) if rank[blist[i]] > rank[y])
            out.append((d, d) if d is not None else (5, max(5, upper)))
        prefix.insert(vecs[y])
        pivots = sorted(prefix.rows, reverse=True)
    return out


def bases(vecs, order, rng):
    rank = {e: i for i, e in enumerate(order)}
    yield "optimum (sanity)", greedy(vecs, rank)
    perm = list(vecs)
    rng.shuffle(perm)
    yield "random basis", greedy(vecs, {e: i for i, e in enumerate(perm)})
    for p in (0.5, 0.75):
        sample = [e for e in vecs if rng.random() < p]
        f = greedy({e: vecs[e] for e in sample}, rank)
        rest = [e for e in perm if e not in f]
        pref = {e: i for i, e in enumerate(list(f) + rest)}
        yield "sample optimum p=%.2f, extended" % p, greedy(vecs, pref)
    # greedy for (quantile cell, then random): 16 cells
    cell = max(1, len(order) // 16)
    pref = {e: (rank[e] // cell, rng.random()) for e in vecs}
    yield "16 cells, random inside", greedy(vecs, pref)


def main():
    sizes = [int(a) for a in sys.argv[1:]] or [128]
    only = __import__("os").environ.get("FAMILY", "")
    for n in sizes:
        print("n = %d" % n)
        for name, vecs, order in families(n, random.Random(1000 + n)):
            if only not in name:
                continue
            print("  %s" % name)
            rng = random.Random(5)
            for tag, basis in bases(vecs, order, rng):
                res = explanation_lengths(vecs, order, sorted(basis))
                w = len(res)
                hist = [sum(1 for d, _ in res if d == k) / w for k in (1, 2, 3, 4, 5)]
                lo = sum(d for d, _ in res) / w
                hi = sum(u for _, u in res) / w
                print("    %-32s d=1 %.2f  2 %.2f  3 %.2f  4 %.2f  5+ %.2f"
                      "   mean d between %.2f and %.2f"
                      % (tag, hist[0], hist[1], hist[2], hist[3], hist[4], lo, hi))
                sys.stdout.flush()




# ------------------------------------------------------------------ hidden X
def hidden_winners(vecs, order, basis):
    """The hidden set X = B ∩ G: contract the basis labels that lose."""
    from explore_sample_basis import project
    rank = {e: i for i, e in enumerate(order)}
    truth = greedy(vecs, rank)
    x = [b for b in basis if b in truth]
    xs = set(x)
    drop = [b for b in basis if b not in xs]
    dropped = set(drop)
    keep = [e for e in order if e not in dropped]
    sub = project({e: vecs[e] for e in keep}, [vecs[c] for c in drop])
    return sub, keep, x


def main_hidden():
    sizes = [int(a) for a in sys.argv[2:]] or [128]
    only = __import__("os").environ.get("FAMILY", "")
    for n in sizes:
        print("n = %d, hidden X = B ∩ G" % n)
        for name, vecs, order in families(n, random.Random(1000 + n)):
            if only not in name:
                continue
            print("  %s" % name)
            rng = random.Random(5)
            q = len(greedy(vecs, {e: i for i, e in enumerate(order)}))
            for tag, basis in bases(vecs, order, rng):
                sub, keep, x = hidden_winners(vecs, order, sorted(basis))
                res = explanation_lengths(sub, keep, x)
                w = len(res)
                assert w == len(x)
                hist = [sum(1 for d, _ in res if d == k) / w for k in (1, 2, 3, 4, 5)]
                print("    %-32s |X|/q %.2f   d=1 %.2f  2 %.2f  3 %.2f  4 %.2f  5+ %.2f"
                      "   mean d between %.2f and %.2f"
                      % (tag, w / q, hist[0], hist[1], hist[2], hist[3], hist[4],
                         sum(d for d, _ in res) / w, sum(u for _, u in res) / w))
                sys.stdout.flush()


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "hidden":
        main_hidden()
    else:
        main()
