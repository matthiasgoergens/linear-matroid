"""Randomised checks of the lemmas of SHORT_GAPS.md on small binary matroids.

  L1  partner map: gaps do not increase along y -> a(y) -> K(a(y)) -> ...,
      every orbit ends in a mutual pair, and the price interval of every
      outsider contains the interval of a mutual pair.
  L2  a mutual pair (w, y) is parallel in M / (labels before w), and no
      label strictly between them is exchangeable with either.
  L3  tightening keeps the optimum, and an order is tight exactly when it
      lists a maximal chain of flats block by block.
  L4  prices with k tolerated exchanges: any point of
      [rank of the (k+1)-st heaviest neighbour, rank(y) - 1], chosen
      independently per outsider, satisfies (1) on every unselected exchange.
  L5  low-rank perturbation: G(M/L) <= G(M) - L <= G(M \\ L), and the two
      outer sets differ in at most |L| labels.
  L6  adapted levels: for any basis B and any order, a level at which B has
      deficit zero before and after has its winner among the minima of the
      fundamental cocircuits of B; a basis with one label per block has
      deficit zero everywhere and its cocircuit minima are exactly G.

Run:  nice uv run python explore_short_gaps_checks.py [trials]
"""
import random
import sys


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def greedy(items):
    local = {}
    inb = [False] * len(items)
    circ = {}
    for k, v in enumerate(items):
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


def rank(vs):
    local = {}
    for v in vs:
        while v:
            p = v.bit_length() - 1
            if p not in local:
                local[p] = v
                break
            v ^= local[p]
    return len(local)


def contract(items, lset):
    """Representation of M / L on the remaining positions (None at L)."""
    local = {}
    for k in lset:
        v = items[k]
        while v:
            p = v.bit_length() - 1
            if p not in local:
                local[p] = v
                break
            v ^= local[p]
    out = []
    for k, v in enumerate(items):
        if k in lset:
            out.append(None)
            continue
        # canonical coset representative: cancel every pivot bit
        for p in sorted(local, reverse=True):
            if (v >> p) & 1:
                v ^= local[p]
        out.append(v)
    return out


def one_trial(rng):
    n = rng.randint(4, 16)
    dim = rng.randint(2, max(2, n - 2))
    style = rng.randrange(3)
    if style == 0:
        items = [rng.getrandbits(dim) for _ in range(n)]
    elif style == 1:                      # sparse columns
        items = []
        for _ in range(n):
            v = 0
            for _ in range(rng.randint(1, 3)):
                v |= 1 << rng.randrange(dim)
            items.append(v)
    else:                                 # pairs modulo earlier labels
        items = []
        for i in range(n // 2):
            b = 1 << i
            f = rng.getrandbits(i) if i else 0
            pair = [b, b | f]
            rng.shuffle(pair)
            items += pair
    inb, circ = greedy(items)
    n = len(items)
    N = {f: m ^ (1 << f) for f, m in circ.items()}
    a = {f: nf.bit_length() - 1 for f, nf in N.items()}
    K = {}
    for f in sorted(N):
        for b in bits(N[f]):
            K.setdefault(b, f)

    # L1
    for y in N:
        cur = y
        lo, hi = a[y], y
        while True:
            w = a[cur]
            nxt = K[w]
            assert lo <= w and nxt <= hi and w < nxt
            assert nxt - a[nxt] <= nxt - w <= cur - w
            lo, hi = w, nxt
            if a[nxt] == w:
                break
            cur = nxt
        assert a[y] <= lo and hi <= y

    # L2
    for w, y in K.items():
        if a[y] != w:
            continue
        before = items[:w]
        r0 = rank(before)
        assert rank(before + [items[w]]) == r0 + 1
        assert rank(before + [items[y]]) == r0 + 1
        assert rank(before + [items[w], items[y]]) == r0 + 1
        for z in range(w + 1, y):
            if inb[z]:
                assert not (N[y] >> z) & 1
            elif z in N:
                assert not (N[z] >> w) & 1

    # L3
    after = {}
    for f in N:
        after.setdefault(a[f], []).append(f)
    order = []
    for k in range(n):
        if inb[k]:
            order.append(k)
            order.extend(after.get(k, []))
    order += [k for k in range(n) if items[k] == 0]
    t_items = [items[k] for k in order]
    t_inb, t_circ = greedy(t_items)
    assert [order[k] for k in range(n) if t_inb[k]] == \
        [k for k in range(n) if inb[k]]
    # block by block: the labels up to the next winner form a flat
    for k in range(1, n + 1):
        if k == n or t_inb[k]:
            pre = t_items[:k]
            r0 = rank(pre)
            for z in range(k, n):
                if t_items[z]:
                    assert rank(pre + [t_items[z]]) == r0 + 1
    # converse on the original order: tight iff every prefix that ends
    # just before a winner is a flat (loops aside)
    tight = all(all(not inb[z] for z in range(a[f] + 1, f)) for f in N)
    flag = True
    for k in range(1, n):
        if inb[k]:
            pre = items[:k]
            r0 = rank(pre)
            if any(items[z] and rank(pre + [items[z]]) == r0
                   for z in range(k, n)):
                flag = False
    assert tight == flag

    # L6: adapted levels of an arbitrary basis.  Level i (the i-th winner
    # g_i, prefix flat F_i) is adapted when B meets F_(i-1) in i-1 labels and
    # F_i in i labels; then the lightest label of some fundamental cocircuit
    # of B is g_i.  A basis with one label per block of a tight order is
    # adapted at every level.
    winners = [k for k in range(n) if inb[k]]
    level = [0] * n                 # number of winners at or before k's flat
    cnt = 0
    for k in range(n):
        if inb[k]:
            cnt += 1
            level[k] = cnt
        elif k in N:
            level[k] = sum(1 for g in winners if g <= a[k])
        else:
            level[k] = 0            # loop
    for trial in range(2):
        seq = [k for k in range(n) if items[k]]
        if trial == 0:
            rng.shuffle(seq)
        else:                       # one label per block: adapted everywhere
            pick = {}
            for k in seq:
                pick.setdefault(level[k], []).append(k)
            first = [rng.choice(v) for v in pick.values()]
            seq = first + [k for k in seq if k not in first]
        local = {}
        b_in = {}
        b_circ = {}
        for k in seq:
            v = items[k]
            mask = 1 << k
            while v:
                p = v.bit_length() - 1
                if p not in local:
                    local[p] = (v, mask)
                    b_in[k] = True
                    break
                v, mask = v ^ local[p][0], mask ^ local[p][1]
            else:
                b_circ[k] = mask
        rows = {k: 1 << k for k in b_in}
        for y, mask in b_circ.items():
            for b in bits(mask ^ (1 << y)):
                rows[b] |= 1 << y
        minima = {(row & -row).bit_length() - 1 for row in rows.values()}
        assert all(inb[k] for k in minima)
        inside = [0] * (len(winners) + 1)
        for k in b_in:
            inside[level[k]] += 1
        run = 0
        deficit = [0]
        for i in range(1, len(winners) + 1):
            run += inside[i]
            deficit.append(i - run)
        for i in range(1, len(winners) + 1):
            if deficit[i - 1] == 0 and deficit[i] == 0:
                assert winners[i - 1] in minima
        if trial == 1:
            assert all(d == 0 for d in deficit)
            assert minima == set(winners)

    # L4
    for k in range(4):
        sel = {}
        p = {}
        for f, nf in N.items():
            m = nf
            s = 0
            for _ in range(k):
                if m:
                    top = 1 << (m.bit_length() - 1)
                    m ^= top
                    s |= top
            sel[f] = s
            lo = m.bit_length()            # rank of heaviest unselected, or 0
            p[f] = rng.randint(lo, f)      # rank(f) - 1 = f
        pb = {}
        for f, nf in N.items():
            for b in bits(nf & ~sel[f]):
                pb[b] = min(pb.get(b, n), p[f])
        for f, nf in N.items():
            for b in bits(nf & ~sel[f]):
                assert b + 1 <= pb[b] <= p[f] < f + 1

    # L5
    lset = set(rng.sample(range(n), rng.randint(0, n // 3)))
    g = {k for k in range(n) if inb[k]}
    rest = [k for k in range(n) if k not in lset]
    d_inb, _ = greedy([items[k] for k in rest])
    g_del = {rest[i] for i in range(len(rest)) if d_inb[i]}
    con = contract(items, lset)
    c_inb, _ = greedy([con[k] for k in rest])
    g_con = {rest[i] for i in range(len(rest)) if c_inb[i]}
    assert g_con <= (g - lset) <= g_del
    assert len(g_del) - len(g_con) <= len(lset)
    return len(N), sum(1 for w, y in K.items() if a[y] == w), tight


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    rng = random.Random(11)
    outs = mut = tights = 0
    for _ in range(trials):
        o, m, t = one_trial(rng)
        outs += o
        mut += m
        tights += t
    print("trials %d: all assertions passed; outsiders %d, mutual pairs %d,"
          " tight orders %d" % (trials, outs, mut, tights))


if __name__ == "__main__":
    main()
