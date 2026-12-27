"""Search for orders of the self-dual Reed-Muller matroid with expensive menus.

    nice uv run --with scipy --with numpy python explore_wide_orders.py [m] [steps] [seed]

SHORT_GAPS.md statement C asks whether some order of RM((m-1)/2, m) defeats
the width menu as well as the gap sum; only random hyperplane trees were
measured there (0.25 to 0.35 menu bits per label).  This script hill-climbs
over all orders, maximising the hybrid menu cost of SHORT_GAPS Proposition 4
(`analyse(...)["best"]`, without its additive 7n), starting from a random
hyperplane tree and from a uniformly random order.  A move takes one label
out and reinserts it elsewhere.  For the best order found it prints the
mutual pairs, the exact width of their closure order, the menu bits per
label and the number of passes of iterated nomination on a public basis.
"""
import random
import sys

from explore_short_gaps import analyse, eliminate_seq
from explore_short_gaps_boruvka import run
from explore_short_gaps_rm import hyperplane_order, rm_columns


def score(cols, order, rng):
    n = len(order)
    items = [cols[x] for x in order]
    _, circ = eliminate_seq(items, range(n))
    N = {f: mask ^ (1 << f) for f, mask in circ.items()}
    st = analyse(n, N, [0] * n, rng, check=False)
    return st["best"][0] / n, st


def describe(tag, cols, order, rng):
    n = len(order)
    s, st = score(cols, order, rng)
    short, wd, _ = st["detail"][1]
    items = [cols[x] for x in order]
    ident = sorted(range(n), key=lambda k: order[k])
    pub, _ = eliminate_seq(items, ident)
    basis_ids = [order[k] for k in range(n) if pub[k]]
    res = run(("RM", cols, order, basis_ids))
    print("  %-22s menu %.2f bits/label (%s)  mutual %d  width %d  scale %.2f"
          "  nomination passes %.1f, left %d"
          % (tag, s, st["best"][1], st["mutual"], wd, st["scale_all"] / n,
             res[3], res[5]))
    sys.stdout.flush()
    return s


def climb(cols, order, steps, rng, local):
    order = list(order)
    n = len(order)
    best, _ = score(cols, order, rng)
    for _ in range(steps):
        i = rng.randrange(n)
        if local:
            j = min(n - 1, max(0, i + rng.randint(-8, 8)))
        else:
            j = rng.randrange(n)
        if i == j:
            continue
        cand = list(order)
        x = cand.pop(i)
        cand.insert(j, x)
        s, _ = score(cols, cand, rng)
        if s >= best:
            best, order = s, cand
    return order


def main():
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    r = (m - 1) // 2
    rng = random.Random(seed)
    cols, dim = rm_columns(m, r)
    n = 1 << m
    print("RM(%d,%d) n=%d rank=%d, %d steps, seed %d" % (r, m, n, dim, steps, seed))
    tree, _ = hyperplane_order(m, rng)
    rand = list(range(n))
    rng.shuffle(rand)
    for tag, start in (("hyperplane tree", tree), ("random order", rand)):
        describe(tag + ", start", cols, start, rng)
        for local in (True, False):
            found = climb(cols, start, steps, rng, local)
            describe(tag + (", local" if local else ", global"), cols, found, rng)


if __name__ == "__main__":
    main()
