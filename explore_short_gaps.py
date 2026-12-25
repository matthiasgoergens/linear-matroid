"""Short-gap exchange pairs before and after cheap preparations.

Binary matroids only (columns are Python ints over GF(2)).  For a matroid
and a weight order this computes the optimum G, the partner a(y) of every
outsider, the gaps, the *mutual pairs* (SHORT_GAPS.md section 2) and the
cost in advice bits of the price menu of PRICE_CHAIN.md / FOR_CODEX.md
section 39, in the hybrid form

    bits = 2 * sum over long mutual pairs of log2(n / gap)
           + (#short mutual winners) * log2(width of their closure order),

minimised over the threshold theta (short means gap < n / theta).  The
width is exact (Dilworth, by bipartite matching on the transitive closure).

A *preparation* is modelled by the set of inequalities it certifies.  After
it, only the exchange edges of G that are not implied by the certified
partial order remain; partners, gaps, mutual pairs and the closure order are
recomputed on that unresolved graph.  The decoder of the menu is allowed to
use: the transcript, G, every exchange edge of G (insider below outsider)
and "every other unresolved neighbour of y is below a'(y)".

Preparations:
  none
  nom     nomination rounds on a public basis B: every fundamental
          cocircuit of B reports its lightest member, every fundamental
          circuit its heaviest (two rounds, with suspension as in
          NOMINATION.md).  Certified: the extreme against the other members.
  cells   theta = 16 quantile cells (certified: cell order).
  local   full sort inside every fundamental circuit or cocircuit of B with
          at most 6 members.
  nom+cells

Run:  nice uv run --with scipy python explore_short_gaps.py [n] [seed]
"""
import math
import random
import sys

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def eliminate_seq(items, seq):
    """Greedy over positions in the order `seq`.  Returns (inb by position,
    {outsider position: circuit mask over positions, outsider included})."""
    local = {}
    inb = [False] * len(items)
    circ = {}
    for k in seq:
        v = items[k]
        if v == 0:
            continue
        mask = 1 << k
        while v:
            p = v.bit_length() - 1
            b = local.get(p)
            if b is None:
                local[p] = (v, mask)
                inb[k] = True
                break
            v ^= b[0]
            mask ^= b[1]
        else:
            circ[k] = mask
    return inb, circ


def closure(direct):
    """direct[p] = mask of positions certified below p (all below p in the
    true order).  Returns the transitive closure in the same format."""
    n = len(direct)
    out = [0] * n
    for p in range(n):
        acc = 0
        d = direct[p]
        while d:
            q = d.bit_length() - 1
            d ^= 1 << q
            if not (acc >> q) & 1:
                acc |= out[q] | (1 << q)
                d &= ~acc
        out[p] = acc
    return out


def width(elems, prec):
    """Largest antichain of the poset `prec` restricted to `elems`."""
    m = len(elems)
    if m == 0:
        return 0
    index = {p: i for i, p in enumerate(elems)}
    wmask = 0
    for p in elems:
        wmask |= 1 << p
    # compress every predecessor mask to the m chosen positions, then let
    # numpy unpack the bits
    dense = np.zeros((m, m), dtype=np.uint8)
    nbytes = (elems[-1] >> 3) + 1
    sel = np.array(elems, dtype=np.int64)
    for i, p in enumerate(elems):
        raw = np.frombuffer((prec[p] & wmask).to_bytes(nbytes, "little"),
                            dtype=np.uint8)
        dense[i] = np.unpackbits(raw, bitorder="little")[sel]
    if not dense.any():
        return m
    # dense[i, j] = 1 when elems[j] precedes elems[i]
    g = csr_matrix(dense.T)
    match = maximum_bipartite_matching(g, perm_type="column")
    return m - int((match >= 0).sum())


def analyse(n, N, direct, rng, check=True):
    """N: {outsider position: mask of exchangeable insiders}.  Returns a dict
    of statistics for the unresolved graph after the transcript `direct`."""
    below = closure(direct)
    U = {}
    for f, nf in N.items():
        u = nf & ~below[f]
        if u:
            U[f] = u
    a = {f: u.bit_length() - 1 for f, u in U.items()}
    K = {}
    touched = 0
    for f in sorted(U):
        new = U[f] & ~touched
        for w in bits(new):
            K[w] = f
        touched |= U[f]
    W = set(a.values())
    mutual = sorted(w for w in W if a[K[w]] == w)
    gap = {w: K[w] - w for w in mutual}

    d2 = list(direct)
    for f, nf in N.items():
        d2[f] |= nf
    for f, u in U.items():
        d2[a[f]] |= u ^ (1 << a[f])
    prec = closure(d2)

    if check:
        # prices: one point per mutual pair, inherited along w -> a(K(w)).
        q = {}
        for w in sorted(W, reverse=True):
            if a[K[w]] == w:
                q[w] = rng.randint(w + 1, K[w])
            else:
                q[w] = q[a[K[w]]]
        for f, u in U.items():
            p = q[a[f]]
            assert p <= f, "price not below outsider"
            assert u.bit_length() <= p, "price below an unresolved insider"

    scale_all = sum(2 * math.log2(n / gap[w]) for w in mutual)
    best = (scale_all, "scale")
    detail = {}
    cache = {}
    for theta in (1, 16, 64):
        lim = n / theta if theta > 1 else n + 1
        short = [w for w in mutual if gap[w] < lim]
        longbits = sum(2 * math.log2(n / gap[w]) for w in mutual
                       if gap[w] >= lim)
        key = len(short)        # the short sets are nested, so size is a key
        if key not in cache:
            cache[key] = width(short, prec)
        wd = cache[key]
        total = longbits + (len(short) * math.log2(wd) if wd > 1 else 0.0)
        detail[theta] = (len(short), wd, total)
        if total < best[0]:
            best = (total, "theta=%d" % theta)

    # greedy induced matching among mutual pairs with gap < n/16
    chosen_w = 0
    chosen_f = []
    for w in mutual:
        if gap[w] >= n / 16:
            continue
        f = K[w]
        if U[f] & chosen_w:
            continue
        if any((U[g] >> w) & 1 for g in chosen_f):
            continue
        chosen_w |= 1 << w
        chosen_f.append(f)

    return {
        "edges": sum(bin(u).count("1") for u in U.values()),
        "unres_out": len(U),
        "unres_in": bin(touched).count("1"),
        "W": len(W),
        "mutual": len(mutual),
        "scale_all": scale_all,
        "detail": detail,
        "best": best,
        "im": len(chosen_f),
    }


# ---------------------------------------------------------------- preparations

def fundamental(items, bpos):
    n = len(items)
    inset = set(bpos)
    seq = sorted(bpos) + [k for k in range(n) if k not in inset]
    inb, circ = eliminate_seq(items, seq)
    rows = {k: 1 << k for k in range(n) if inb[k]}
    for y, mask in circ.items():
        for b in bits(mask ^ (1 << y)):
            rows[b] |= 1 << y
    return inb, circ, rows


def prep_nom(items, bpos, rounds=2):
    n = len(items)
    inb, circ, rows = fundamental(items, bpos)
    direct = [0] * n
    cost = 0
    susp = 0
    for _ in range(rounds):
        new = 0
        for b, row in rows.items():
            live = row & ~susp
            cost += bin(live).count("1") - 1
            low = live & -live
            nom = low.bit_length() - 1
            for o in bits(live ^ low):
                direct[o] |= low
            if not inb[nom]:
                new |= low
        susp |= new
    susp = 0
    for _ in range(rounds):
        new = 0
        for y, col in circ.items():
            live = col & ~susp
            cost += bin(live).count("1") - 1
            top = live.bit_length() - 1
            direct[top] |= live ^ (1 << top)
            if inb[top]:
                new |= 1 << top
        susp |= new
    return direct, cost


def prep_cells(items, theta=16):
    n = len(items)
    direct = [0] * n
    starts = [(c * n) // theta for c in range(theta + 1)]
    for c in range(1, theta):
        s = starts[c]
        prev = ((1 << s) - 1) ^ ((1 << starts[c - 1]) - 1)
        direct[s] |= prev
        for p in range(s + 1, starts[c + 1]):
            direct[p] |= 1 << s
    return direct, int(n * math.log2(theta))


def prep_cellnom(items, ident, theta=16):
    """Quantile cells, then one nomination phase inside every cell minor
    (M / earlier cells) | cell, on the public basis of that minor that is
    greedy by label id.  The cell minors are public once the cells are known,
    and contraction can create small circuits that M does not have."""
    n = len(items)
    direct, cost = prep_cells(items, theta)
    starts = [(c * n) // theta for c in range(theta + 1)]
    pivots = {}
    pmask = 0
    for c in range(theta):
        lo, hi = starts[c], starts[c + 1]
        vec = {}
        for k in range(lo, hi):
            # canonical representative modulo the earlier cells: cancel
            # every pivot bit, not only the leading one
            v = items[k]
            t = v & pmask
            while t:
                p = t.bit_length() - 1
                v ^= pivots[p]
                t = v & pmask & ((1 << p) - 1)
            vec[k] = v
        seq = sorted((k for k in range(lo, hi) if vec[k]),
                     key=lambda k: ident[k])
        local = {}
        inb = {}
        circ = {}
        for k in seq:
            v = vec[k]
            mask = 1 << k
            while v:
                p = v.bit_length() - 1
                b = local.get(p)
                if b is None:
                    local[p] = (v, mask)
                    inb[k] = True
                    break
                v ^= b[0]
                mask ^= b[1]
            else:
                circ[k] = mask
        rows = {k: 1 << k for k in inb}
        for y, mask in circ.items():
            top = mask.bit_length() - 1
            direct[top] |= mask ^ (1 << top)
            cost += bin(mask).count("1") - 1
            for b in bits(mask ^ (1 << y)):
                rows[b] |= 1 << y
        for row in rows.values():
            low = row & -row
            cost += bin(row).count("1") - 1
            for o in bits(row ^ low):
                direct[o] |= low
        # contract the whole cell for the later cells
        for k in range(lo, hi):
            v = vec[k]
            while v:
                p = v.bit_length() - 1
                if p not in pivots:
                    pivots[p] = v
                    pmask |= 1 << p
                    break
                v ^= pivots[p]
    return direct, cost


def prep_local(items, bpos, size=6):
    n = len(items)
    inb, circ, rows = fundamental(items, bpos)
    direct = [0] * n
    cost = 0
    for mask in list(circ.values()) + list(rows.values()):
        c = bin(mask).count("1")
        if 2 <= c <= size:
            ps = list(bits(mask))
            cost += int(math.ceil(c * math.log2(c)))
            for i in range(1, c):
                direct[ps[i]] |= 1 << ps[i - 1]
    return direct, cost


def union(d1, d2):
    return [x | y for x, y in zip(d1, d2)]


# -------------------------------------------------------------------- families
# Every family returns (name, vecs by id, order of ids lightest first,
# public basis ids).

def pair_order(blocks, rng, swap=True):
    """blocks: list of lists of ids; inside a block the first id is listed
    first unless swapped."""
    order = []
    for blk in blocks:
        blk = list(blk)
        if swap and len(blk) == 2 and rng.random() < 0.5:
            blk.reverse()
        order.extend(blk)
    return order


def fam_pairs(n, rng):
    m = n // 2
    vecs = []
    for i in range(m):
        vecs += [1 << i, 1 << i]
    blocks = [[2 * i, 2 * i + 1] for i in range(m)]
    rng.shuffle(blocks)
    return "parallel pairs", vecs, pair_order(blocks, rng), list(range(0, n, 2))


def fam_doubled_cycle(n, rng):
    m = n // 2
    vecs = []
    for i in range(m - 1):
        vecs += [1 << i, 1 << i]
    last = (1 << (m - 1)) - 1
    vecs += [last, last]
    blocks = [[2 * i, 2 * i + 1] for i in range(m)]
    rng.shuffle(blocks)
    return ("doubled cycle", vecs, pair_order(blocks, rng),
            list(range(0, n - 2, 2)))


def fam_ladder(n, rng):
    m = (n - 1) // 3
    vecs = []
    rungs = []
    for i in range(m + 1):          # rung i joins bottom i and top i
        rungs.append(len(vecs))
        vecs.append((1 << (2 * i)) | (1 << (2 * i + 1)))
    blocks = []
    basis = list(rungs)
    for i in range(m):
        bot = len(vecs)
        vecs.append((1 << (2 * i)) | (1 << (2 * i + 2)))
        top = len(vecs)
        vecs.append((1 << (2 * i + 1)) | (1 << (2 * i + 3)))
        blocks.append([bot, top])
        basis.append(bot)
    rng.shuffle(rungs)
    rng.shuffle(blocks)
    return ("ladder, light rungs", vecs, rungs + pair_order(blocks, rng),
            basis)


def fam_hubs(n, rng):
    s = max(2, int(math.isqrt(n)))
    m = (n - s) // 2
    vecs = [1 << j for j in range(s)]
    blocks = []
    basis = list(range(s))
    for i in range(m):
        b = 1 << (s + i)
        hub = rng.getrandbits(s) or 1
        blocks.append([len(vecs), len(vecs) + 1])
        basis.append(len(vecs))
        vecs += [b, b | hub]
    hubs = list(range(s))
    rng.shuffle(hubs)
    rng.shuffle(blocks)
    return ("sqrt(n) light hubs + pairs", vecs,
            hubs + pair_order(blocks, rng), basis)


def fam_levels(n, rng, levels, fanin):
    """Pair i is (b_i, b_i + sum of some b_j of lower levels).  fanin None:
    each lower b_j with probability 1/2; an integer: that many b_j from the
    previous level.  levels None: one pair per level."""
    m = n // 2
    if levels is None:
        levels = m
    lev = [(i * levels) // m for i in range(m)]
    bylev = {}
    for i in range(m):
        bylev.setdefault(lev[i], []).append(i)
    vecs = []
    for i in range(m):
        b = 1 << i
        f = 0
        if lev[i] > 0:
            if fanin is None:
                lowest = bylev[lev[i]][0]
                f = rng.getrandbits(lowest)
            else:
                prev = bylev[lev[i] - 1]
                for j in rng.sample(prev, min(fanin, len(prev))):
                    f |= 1 << j
        vecs += [b, b | f]
    blocks = []
    for l in range(levels):
        blk = [[2 * i, 2 * i + 1] for i in bylev.get(l, [])]
        rng.shuffle(blk)
        blocks += blk
    name = "levels=%d fan-in=%s" % (levels, "half" if fanin is None else fanin)
    return name, vecs, pair_order(blocks, rng), list(range(0, 2 * m, 2))


def fam_band(n, rng, w, radius):
    m = n // 2
    vecs = []
    for i in range(m):
        lo = max(0, i - w)
        hi = min(m, i + w + 1)
        f = (rng.getrandbits(hi - lo) << lo) | (1 << i)
        vecs += [1 << i, f]
    keys = [k + rng.uniform(0, radius) for k in range(2 * m)]
    order = sorted(range(2 * m), key=lambda k: keys[k])
    return ("band w=%d, shuffle %d" % (w, radius), vecs, order,
            list(range(0, 2 * m, 2)))


def tighten(vecs, order, rng):
    items = [vecs[x] for x in order]
    inb, circ = eliminate_seq(items, range(len(items)))
    after = {}
    for f, mask in circ.items():
        top = (mask ^ (1 << f)).bit_length() - 1
        after.setdefault(top, []).append(f)
    out = []
    for k in range(len(items)):
        if inb[k]:
            out.append(order[k])
            sel = after.get(k, [])
            rng.shuffle(sel)
            out.extend(order[f] for f in sel)
    loops = [order[k] for k in range(len(items)) if items[k] == 0]
    return out + loops


def fam_random_tight(n, rng):
    m = n // 2
    vecs = [1 << i for i in range(m)] + [rng.getrandbits(m) or 1
                                         for _ in range(n - m)]
    order = list(range(n))
    rng.shuffle(order)
    return ("random binary, random order tightened", vecs,
            tighten(vecs, order, rng), list(range(m)))


def fam_hyper(n, rng, tight_random):
    """2-degenerate 3-uniform hypergraph: vertex u >= 4 arrives with two
    hyperedges {u,a,b}, {u,c,d} on earlier vertices.  Four unit columns
    make the base."""
    m = (n - 4) // 2
    vecs = [1 << j for j in range(4)]
    blocks = [[j] for j in range(4)]
    basis = list(range(4))
    for i in range(m):
        u = 4 + i
        while True:
            a, b = rng.sample(range(u), 2)
            c, d = rng.sample(range(u), 2)
            if {a, b} != {c, d}:
                break
        blocks.append([len(vecs), len(vecs) + 1])
        basis.append(len(vecs))
        vecs.append((1 << u) | (1 << a) | (1 << b))
        vecs.append((1 << u) | (1 << c) | (1 << d))
    if tight_random:
        order = list(range(len(vecs)))
        rng.shuffle(order)
        return ("3-hypergraph, random order tightened", vecs,
                tighten(vecs, order, rng), basis)
    return ("3-hypergraph, growth flag order", vecs,
            pair_order(blocks, rng), basis)


def fam_twotree(n, rng, tight_random):
    """Graphic control: vertex u is joined to both ends of a random earlier
    edge."""
    m = (n - 1) // 2
    vecs = [0b11]
    edges = [(0, 1)]
    blocks = [[0]]
    basis = [0]
    for i in range(m):
        u = 2 + i
        a, b = edges[rng.randrange(len(edges))]
        blocks.append([len(vecs), len(vecs) + 1])
        basis.append(len(vecs))
        vecs.append((1 << u) | (1 << a))
        vecs.append((1 << u) | (1 << b))
        edges += [(u, a), (u, b)]
    if tight_random:
        order = list(range(len(vecs)))
        rng.shuffle(order)
        return ("2-tree graph, random order tightened", vecs,
                tighten(vecs, order, rng), basis)
    return "2-tree graph, growth flag order", vecs, pair_order(blocks, rng), basis


# ---------------------------------------------------------------------- report

def kgap_sums(n, N):
    """2 * sum log2(n / Delta_k) for k = 0, 1, 2, where the interval of y
    with k tolerated exchanges is [rank of the (k+1)-st heaviest neighbour,
    rank(y) - 1]."""
    out = []
    for k in range(3):
        s = 0.0
        for f, nf in N.items():
            m = nf
            for _ in range(k):
                if m:
                    m ^= 1 << (m.bit_length() - 1)
            lo = m.bit_length() - 1      # -1 when fewer than k+1 neighbours
            s += 2 * math.log2(n / (f - lo))
        out.append(s)
    return out


def report(fam, rng, preps=("none", "nom", "local", "cells", "nom+cells",
                            "cellnom")):
    name, vecs, order, basis = fam
    n = len(order)
    pos = {x: k for k, x in enumerate(order)}
    items = [vecs[x] for x in order]
    inb, circ = eliminate_seq(items, range(n))
    N = {f: mask ^ (1 << f) for f, mask in circ.items()}
    bpos = [pos[x] for x in basis]
    r = sum(inb)
    diff = sum(1 for k in bpos if not inb[k])
    gaps = [f - (nf.bit_length() - 1) for f, nf in N.items()]
    short = sum(1 for g in gaps if g < n / 16)
    ks = kgap_sums(n, N)
    print("%s   n=%d rank=%d  |B-G|=%d" % (name, n, r, diff))
    print("  outsiders %d, gap < n/16: %d;  scale code bits/n with k tolerated"
          " exchanges: k=0 %.2f  k=1 %.2f  k=2 %.2f"
          % (len(N), short, ks[0] / n, ks[1] / n, ks[2] / n))
    print("  %-10s %7s %7s %7s %7s %7s %9s %14s %7s %s"
          % ("prep", "cmp/n", "unresY", "unresB", "W'", "mutual",
             "scale/n", "short,width@16", "im>=", "best bits/n"))
    for prep in preps:
        if prep == "none":
            direct, cost = [0] * n, 0
        elif prep == "nom":
            direct, cost = prep_nom(items, bpos)
        elif prep == "local":
            direct, cost = prep_local(items, bpos)
        elif prep == "cells":
            direct, cost = prep_cells(items)
        elif prep == "cellnom":
            direct, cost = prep_cellnom(items, order)
        else:
            d1, c1 = prep_nom(items, bpos)
            d2, c2 = prep_cells(items)
            direct, cost = union(d1, d2), c1 + c2
        st = analyse(n, N, direct, rng)
        sh, wd, _ = st["detail"][16]
        print("  %-10s %7.2f %7d %7d %7d %7d %9.2f %8d,%5d %7d %6.2f (%s)"
              % (prep, cost / n, st["unres_out"], st["unres_in"], st["W"],
                 st["mutual"], st["scale_all"] / n, sh, wd, st["im"],
                 st["best"][0] / n, st["best"][1]))
    print()


def cell_sweep(n, seed):
    """Cell-minor nomination against the number of cells, on the orders that
    are tight but not aligned with the public basis."""
    rng = random.Random(seed)
    fams = [
        fam_band(n, rng, 2, 16),
        fam_band(n, rng, 16, 64),
        fam_random_tight(n, rng),
        fam_hyper(n, rng, True),
        fam_twotree(n, rng, True),
    ]
    print("n = %d seed = %d: fraction of outsiders with an unresolved"
          " exchange, and best menu bits/n, after theta cells plus one"
          " nomination phase in every cell minor" % (n, seed))
    print("%-40s %s" % ("family", "  ".join("theta=%-4d      " % t
                                            for t in (1, 4, 16, 64, 256))))
    for name, vecs, order, basis in fams:
        m = len(order)
        items = [vecs[x] for x in order]
        inb, circ = eliminate_seq(items, range(m))
        N = {f: mask ^ (1 << f) for f, mask in circ.items()}
        cells = []
        for theta in (1, 4, 16, 64, 256):
            direct, _ = prep_cellnom(items, order, theta)
            st = analyse(m, N, direct, rng)
            cells.append("%.3f / %5.2f   " % (st["unres_out"] / len(N),
                                              st["best"][0] / m))
        print("%-40s %s" % (name, "  ".join(cells)))


def main():
    if len(sys.argv) > 3 and sys.argv[3] == "cells":
        cell_sweep(int(sys.argv[1]), int(sys.argv[2]))
        return
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 1024
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    rng = random.Random(seed)
    print("n =", n, "seed =", seed)
    print("columns: cmp/n = naive comparison count of the preparation;"
          " unresY/unresB = outsiders/insiders with an unresolved exchange;"
          " W' = distinct unresolved partners; mutual = mutual pairs;"
          " scale/n = 2*sum log2(n/gap) over mutual pairs;"
          " short,width@16 = mutual winners with gap < n/16 and the width"
          " of their closure order; im>= greedy induced matching among them;"
          " best = cheapest hybrid menu.\n")
    fams = [
        fam_pairs(n, rng),
        fam_doubled_cycle(n, rng),
        fam_ladder(n, rng),
        fam_hubs(n, rng),
        fam_levels(n, rng, 16, None),
        fam_levels(n, rng, None, None),
        fam_levels(n, rng, 16, 3),
        fam_levels(n, rng, 4, 3),
        fam_band(n, rng, 2, 16),
        fam_band(n, rng, 16, 64),
        fam_random_tight(n, rng),
        fam_hyper(n, rng, False),
        fam_hyper(n, rng, True),
        fam_twotree(n, rng, False),
        fam_twotree(n, rng, True),
    ]
    for fam in fams:
        report(fam, rng)


if __name__ == "__main__":
    main()
