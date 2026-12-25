"""Iterated nomination with public re-basing (a matroid Boruvka), measured.

One phase on the current minor N (binary, columns over GF(2)):
  * loops of N are certified out for free;
  * choose a public basis B of N (members of the previous basis first, then
    by label id);
  * every fundamental cocircuit of B reports its lightest member: these
    distinct labels are certified in the optimum (minimum of a cocircuit);
  * every fundamental circuit of B reports its heaviest member: certified out;
  * contract the certified winners, delete the certified losers.
Each phase is two set-extrema calls, O(|N|) expected comparisons by the
set-maxima algorithm cited in THEORY.md, whatever the sizes of the circuits.
Nothing here uses the optimum; the script asserts that every certified label
is classified correctly.

Reported: number of phases until the minor is empty (cap 60), the sum over
phases of |N| / n (cost in units of one set-extrema pass over the ground
set), and what is left at the cap.  A bounded cost as n grows is evidence
that the family is linear by this preparation alone; a stall is where it
fails.

Run:  nice uv run --with scipy python explore_short_gaps_boruvka.py [n ...]
"""
import random
import sys

from explore_short_gaps import (analyse, bits, eliminate_seq, fam_band,
                                fam_doubled_cycle, fam_hubs, fam_hyper,
                                fam_ladder, fam_levels, fam_pairs,
                                fam_random_tight, fam_twotree, tighten)


def reduce_all(vec, alive, xs):
    """Contract the positions xs: canonical representatives modulo their
    span."""
    local = {}
    for k in xs:
        v = vec[k]
        while v:
            p = v.bit_length() - 1
            if p not in local:
                local[p] = v
                break
            v ^= local[p]
    pivots = sorted(local, reverse=True)
    pm = 0
    for p in pivots:
        pm |= 1 << p
    for k in alive:
        v = vec[k]
        if v & pm:
            for p in pivots:
                if (v >> p) & 1:
                    v ^= local[p]
            vec[k] = v


def fam_weight(n, rng, w, band=None):
    """n columns with exactly w ones among n/2 rows (w = 2: a random
    multigraph; large w: the dense random matroid), as in FOR_CODEX.md
    section 17.  With band = s the ones of column j lie in the s rows after
    row j/2 (cyclically).  Order: uniformly random, then tightened."""
    r = n // 2
    vecs = []
    for j in range(n):
        if band is None:
            rows = rng.sample(range(r), w)
        else:
            rows = [(j // 2 + d) % r for d in rng.sample(range(band), w)]
        v = 0
        for i in rows:
            v |= 1 << i
        vecs.append(v)
    order = list(range(n))
    rng.shuffle(order)
    name = "weight %d%s" % (w, "" if band is None else " in band %d" % band)
    return name, vecs, tighten(vecs, order, rng), []


def run(fam, cap=60, keep=None):
    """keep = t: also return the inequalities certified by the first t
    phases, as `direct` masks for explore_short_gaps.analyse."""
    name, vecs, order, basis = fam
    n = len(order)
    direct = [0] * n
    pos = {x: k for k, x in enumerate(order)}
    vec = [vecs[x] for x in order]
    ident = list(order)                       # label id by position
    truth, _ = eliminate_seq(vec, range(n))
    alive = [k for k in range(n)]
    pref = {pos[x] for x in basis}
    cost = 0.0
    naive = 0
    history = []
    phases = 0
    while alive and phases < cap:
        loops = [k for k in alive if vec[k] == 0]
        for k in loops:
            assert not truth[k]
        if loops:
            ls = set(loops)
            alive = [k for k in alive if k not in ls]
            if not alive:
                break
        phases += 1
        seq = sorted((k for k in alive if k in pref), key=lambda k: ident[k])
        seq += sorted((k for k in alive if k not in pref),
                      key=lambda k: ident[k])
        inb, circ = eliminate_seq(vec, seq)
        rows = {k: 1 << k for k in alive if inb[k]}
        for y, mask in circ.items():
            for b in bits(mask ^ (1 << y)):
                rows[b] |= 1 << y
        record = keep is not None and phases <= keep
        xs = set()
        for row in rows.values():
            low = row & -row
            xs.add(low.bit_length() - 1)
            naive += bin(row).count("1") - 1
            if record:
                for o in bits(row ^ low):
                    direct[o] |= low
        ys = set()
        for mask in circ.values():
            top = mask.bit_length() - 1
            ys.add(top)
            naive += bin(mask).count("1") - 1
            if record:
                direct[top] |= mask ^ (1 << top)
        for k in xs:
            assert truth[k], "certified winner is not in the optimum"
        for k in ys:
            assert not truth[k], "certified loser is in the optimum"
        cost += 2 * len(alive)
        history.append((len(alive), len(rows), len(xs), len(ys)))
        pref = {k for k in alive if inb[k]}
        gone = xs | ys
        alive = [k for k in alive if k not in gone]
        reduce_all(vec, alive, sorted(xs))
    if keep is not None:
        return name, n, phases, cost / n, naive / n, len(alive), history, \
            direct
    return name, n, phases, cost / n, naive / n, len(alive), history


def sweep(sizes):
    """Density sweep under the tightened random order: does any density make
    both the price menu and the nomination phases expensive?"""
    print("tightened random order.  menu0 = hybrid menu bits/n with no"
          " preparation; menu2 = the same after two nomination phases;"
          " W0, W2 = distinct unresolved partners; passes = set-extrema"
          " passes until the minor is empty (cap 60 phases)")
    print("%-24s %6s %6s %7s %6s %7s %7s %8s %6s"
          % ("family", "n", "W0", "menu0", "W2", "menu2", "phases",
             "passes", "left"))
    for n in sizes:
        rng = random.Random(9)
        fams = []
        for w in (2, 3, 4, 6, 8, 16, 64):
            fams.append(fam_weight(n, rng, w))
        for s in (8, 32, 128):
            fams.append(fam_weight(n, rng, 3, band=s))
            fams.append(fam_weight(n, rng, min(8, s // 2), band=s))
        for fam in fams:
            name, vecs, order, basis = fam
            items = [vecs[x] for x in order]
            m = len(items)
            inb, circ = eliminate_seq(items, range(m))
            N = {f: mask ^ (1 << f) for f, mask in circ.items()}
            st0 = analyse(m, N, [0] * m, rng)
            res = run(fam, keep=2)
            st2 = analyse(m, N, res[7], rng)
            print("%-24s %6d %6d %7.2f %6d %7.2f %7d %8.2f %6d"
                  % (name, m, st0["W"], st0["best"][0] / m, st2["W"],
                     st2["best"][0] / m, res[2], res[3], res[5]))
        print()


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "sweep":
        sweep([int(a) for a in sys.argv[2:]] or [512, 2048])
        return
    sizes = [int(a) for a in sys.argv[1:]] or [512, 2048]
    print("%-40s %6s %7s %9s %9s %6s  first phases |N|,rank,in,out"
          % ("family", "n", "phases", "passes", "naive/n", "left"))
    for n in sizes:
        rng = random.Random(5)
        fams = [
            fam_pairs(n, rng),
            fam_doubled_cycle(n, rng),
            fam_ladder(n, rng),
            fam_hubs(n, rng),
            fam_levels(n, rng, 16, None),
            fam_levels(n, rng, None, None),
            fam_levels(n, rng, 16, 3),
            fam_band(n, rng, 2, 16),
            fam_band(n, rng, 16, 64),
            fam_random_tight(n, rng),
            fam_hyper(n, rng, False),
            fam_hyper(n, rng, True),
            fam_twotree(n, rng, False),
            fam_twotree(n, rng, True),
        ]
        for fam in fams:
            name, m, phases, cost, naive, left, hist = run(fam)
            head = " ".join("%d,%d,%d,%d" % h for h in hist[:3])
            print("%-40s %6d %7d %9.2f %9.1f %6d  %s"
                  % (name, m, phases, cost, naive, left, head))
        print()


if __name__ == "__main__":
    main()
