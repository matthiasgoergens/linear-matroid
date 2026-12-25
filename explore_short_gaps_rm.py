"""Reed-Muller matroids under hierarchical hyperplane orders.

M = column matroid of a generator matrix of RM(r, m): labels are the points
of F_2^m, the column of x lists the monomials of degree <= r evaluated at x.
For m odd and r = (m-1)/2 the code is self-dual: rank n/2, girth and cogirth
2^((m+1)/2), and the affine group acts on the labels.

Order: a random *hyperplane tree*.  The current cell is an affine subspace;
choose a uniformly random affine hyperplane of it, list that half first,
recurse in both halves.  By the Plotkin decomposition the cell minor of a
cell reached by k "second half" steps at depth J is RM(r - k, m - J) up to
an affine change of coordinates, whichever hyperplanes were chosen, so a
label stays alive (neither loop nor coloop of its cell minor) exactly while
k <= r and J - k <= m - r - 1.  The script checks this prediction of the
optimum, prints the gap profile, the menu statistics of explore_short_gaps
and the nomination phases of explore_short_gaps_boruvka.

The family has only about 3n bits of entropy (one hyperplane per cell), so
it is not a lower-bound distribution; see SHORT_GAPS.md section 6.

Run:  nice uv run --with scipy python explore_short_gaps_rm.py [m ...]
"""
import itertools
import math
import random
import sys

from explore_short_gaps import analyse, eliminate_seq, kgap_sums, prep_cells, \
    prep_cellnom, prep_nom, union
from explore_short_gaps_boruvka import run


def rm_columns(m, r):
    monos = []
    for d in range(r + 1):
        for s in itertools.combinations(range(m), d):
            mask = 0
            for i in s:
                mask |= 1 << i
            monos.append(mask)
    cols = []
    for x in range(1 << m):
        v = 0
        for j, mono in enumerate(monos):
            if mono & x == mono:
                v |= 1 << j
        cols.append(v)
    return cols, len(monos)


def hyperplane_order(m, rng):
    """Returns (order, path) where path[x] is the list of branch bits of x."""
    order = []
    path = {}

    def rec(base, basis, bits_so_far):
        d = len(basis)
        if d == 0:
            order.append(base)
            path[base] = bits_so_far
            return
        phi = rng.randrange(1, 1 << d)
        c0 = rng.randrange(2)
        j = phi.bit_length() - 1
        kernel = []
        for i in range(d):
            if i == j:
                continue
            kernel.append(basis[i] ^ basis[j] if (phi >> i) & 1 else basis[i])
        first = base ^ (basis[j] if c0 else 0)
        second = base ^ (0 if c0 else basis[j])
        rec(first, kernel, bits_so_far + [0])
        rec(second, kernel, bits_so_far + [1])

    rec(rng.randrange(1 << m), [1 << i for i in range(m)], [])
    return order, path


def death(pathbits, m, r):
    """(depth at which the label stops being alive, in optimum?)."""
    ones = zeros = 0
    for depth, b in enumerate(pathbits, 1):
        if b:
            ones += 1
            if ones > r:
                return depth, False
        else:
            zeros += 1
            if zeros > m - r - 1:
                return depth, True
    return len(pathbits), ones <= r


def main():
    ms = [int(a) for a in sys.argv[1:]] or [7, 9]
    for m in ms:
        r = (m - 1) // 2
        rng = random.Random(3)
        cols, dim = rm_columns(m, r)
        n = 1 << m
        order, path = hyperplane_order(m, rng)
        items = [cols[x] for x in order]
        inb, circ = eliminate_seq(items, range(n))
        N = {f: mask ^ (1 << f) for f, mask in circ.items()}
        assert sum(inb) == dim
        # optimum and death depth predicted from the branch bits alone
        hist = {}
        for k, x in enumerate(order):
            depth, win = death(path[x], m, r)
            assert win == inb[k], "Plotkin prediction of the optimum failed"
            hist[depth] = hist.get(depth, 0) + 1
        gaps = sorted(f - (nf.bit_length() - 1) for f, nf in N.items())
        for f, nf in N.items():
            depth, _ = death(path[order[f]], m, r)
            # partner lies in the cell in which the label is still alive
            assert f - (nf.bit_length() - 1) < 1 << (m - depth + 1)
        ks = kgap_sums(n, N)
        circ_sizes = sorted(bin(nf).count("1") + 1 for nf in N.values())
        print("RM(%d,%d)  n=%d rank=%d  girth=cogirth=%d  log2 n=%d"
              % (r, m, n, dim, 1 << (m - r), m))
        print("  optimum equals the Plotkin prediction; death depth histogram:",
              " ".join("%d:%d" % (d, hist[d]) for d in sorted(hist)))
        print("  outsider gaps: median %d, 90%% %d, max %d;  fundamental"
              " circuit size: median %d"
              % (gaps[len(gaps) // 2], gaps[(9 * len(gaps)) // 10], gaps[-1],
                 circ_sizes[len(circ_sizes) // 2]))
        print("  scale code bits/n with k tolerated exchanges: k=0 %.2f"
              "  k=1 %.2f  k=2 %.2f" % tuple(s / n for s in ks))
        # public basis unrelated to the order: greedy by point id
        ident = sorted(range(n), key=lambda k: order[k])
        pub_inb, _ = eliminate_seq(items, ident)
        bpos = [k for k in range(n) if pub_inb[k]]
        print("  |B - G| = %d for the public basis B (greedy by point id)"
              % sum(1 for k in bpos if not inb[k]))
        print("  %-10s %7s %7s %7s %7s %9s %14s %7s %s"
              % ("prep", "unresY", "unresB", "W'", "mutual", "scale/n",
                 "short,width@16", "im>=", "best bits/n"))
        for prep in ("none", "nom", "cells", "nom+cells", "cellnom4",
                     "cellnom16", "cellnom64", "cellnom256"):
            if prep == "none":
                direct = [0] * n
            elif prep == "nom":
                direct, _ = prep_nom(items, bpos)
            elif prep == "cells":
                direct, _ = prep_cells(items)
            elif prep.startswith("cellnom"):
                direct, _ = prep_cellnom(items, order, int(prep[7:]))
            else:
                direct = union(prep_nom(items, bpos)[0], prep_cells(items)[0])
            st = analyse(n, N, direct, rng)
            sh, wd, _ = st["detail"][16]
            print("  %-10s %7d %7d %7d %7d %9.2f %8d,%5d %7d %6.2f (%s)"
                  % (prep, st["unres_out"], st["unres_in"], st["W"],
                     st["mutual"], st["scale_all"] / n, sh, wd, st["im"],
                     st["best"][0] / n, st["best"][1]))
        basis_ids = [order[k] for k in bpos]
        res = run(("RM", cols, order, basis_ids))
        print("  iterated nomination: phases %d, passes %.2f, left %d;"
              " first phases |N|,rank,in,out: %s"
              % (res[2], res[3], res[5],
                 " ".join("%d,%d,%d,%d" % h for h in res[6][:4])))
        print("  entropy of the order family: about %.2f n bits"
              % (sum((1 << j) * (m - j + 1) for j in range(m)) / n))
        print()


if __name__ == "__main__":
    main()
