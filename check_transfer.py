"""Brute-force check of the threshold transfer facts of TRANSFER.md.

Setting of PRODUCT_EXACT.md section 1. A sorted chain of points; every
other label has an open bracket between two chain points or sentinels
containing its true position. L parks each bracketed label just after
its lower boundary, R just before its upper boundary, ties by ID.
l_i and r_i are the slots of i in L and R.

    best_i = Y_i(R, l_i),   worst_i = Y_i(L, r_i),

and i is undecided when best_i = 1 and worst_i = 0. The true threshold
of i is the first position at which the other labels, in their true
order, span i.

Checked on random binary matroids:

1. identity (1) of PRODUCT_EXACT: the number of undecided labels is the
   sum of the L and R charges;
2. when the brackets are cells of one partition (no bracket contains a
   boundary of another), i is undecided exactly when its true threshold
   lies in its own cell;
3. in general, undecided implies the true threshold lies in the star
   (lo*, hi*) of the bracket, where
       lo* = min(lo_i, min{lo_e : hi_e > lo_i}),
       hi* = max(hi_i, max{hi_e : lo_e < hi_i});
4. the obstruction: one label with a wide bracket leaves s parallel
   copies of it undecided although none of their true thresholds is in
   its own bracket;
5. the sandwich: if i is undecided, the true prefix below its bracket
   minus the labels crossing its boundaries does not span i, and the
   true prefix up to the top of its bracket plus those crossers does.
"""
import random
import sys


def rank(vecs):
    basis = []
    for c in vecs:
        for b in basis:
            c = min(c, c ^ b)
        if c:
            basis.append(c)
    return len(basis)


def spans(cols, group, x):
    vecs = [cols[j] for j in group]
    return rank(vecs + [cols[x]]) == rank(vecs)


spoiled_cells = [0]


def analyse(cols, pos, points, lo, hi):
    """Per label: (undecided, threshold in own bracket, in star)."""
    n = len(cols)
    pts = set(points)

    def key_L(e):
        return (pos[e], 1, e) if e in pts else (lo[e], 2, e)

    def key_R(e):
        return (pos[e], 1, e) if e in pts else (hi[e], 0, e)

    out = {}
    total_charge = 0
    spoiled_low, spoiled_up = [], []
    for i in range(n):
        others = [e for e in range(n) if e != i]

        def bit(key, slot):
            before = [e for e in others if key(e) < slot]
            return 0 if spans(cols, before, i) else 1

        l_slot, r_slot = key_L(i), key_R(i)
        best, worst = bit(key_R, l_slot), bit(key_L, r_slot)
        assert best >= worst
        c_r = bit(key_R, l_slot) - bit(key_R, r_slot)
        c_l = bit(key_L, l_slot) - bit(key_L, r_slot)
        assert c_r in (0, 1) and c_l in (0, 1)
        total_charge += c_r + c_l
        if i in pts:
            out[i] = (best - worst, None, None)
            continue

        def true_bit(bound):
            before = [e for e in others if pos[e] <= bound]
            return 0 if spans(cols, before, i) else 1

        in_cell = true_bit(lo[i]) == 1 and true_bit(hi[i] - 0.5) == 0
        lo_star = min([lo[i]] + [lo[e] for e in others
                                 if e not in pts and hi[e] > lo[i]])
        hi_star = max([hi[i]] + [hi[e] for e in others
                                 if e not in pts and lo[e] < hi[i]])
        in_star = true_bit(lo_star) == 1 and true_bit(hi_star - 0.5) == 0
        # 5. sandwich: delete the crossers below, contract them above
        cross = [e for e in others if e not in pts
                 and (lo[e] < lo[i] < hi[e] or lo[e] < hi[i] < hi[e])]
        if best - worst:
            below = [e for e in others if pos[e] <= lo[i] and e not in cross]
            above = [e for e in others if pos[e] < hi[i] or e in cross]
            assert not spans(cols, below, i)
            assert spans(cols, above, i)
        out[i] = (best - worst, in_cell, in_star)
        if best - worst:
            if true_bit(lo[i]) == 0:
                spoiled_low.append(i)
            if true_bit(hi[i] - 0.5) == 1:
                spoiled_up.append(i)

    # 6. cells spoiled from below (above) by crossers: any family with
    # pairwise disjoint brackets has at most r(W) members, W the labels
    # crossing a lower (upper) boundary of the family.
    for family, bound in ((spoiled_low, lo), (spoiled_up, hi)):
        chain, top = [], -2
        for i in sorted(family, key=lambda e: hi[e]):
            if lo[i] >= top:
                chain.append(i)
                top = hi[i]
        cuts = {bound[i] for i in chain}
        w = [e for e in range(n) if e not in pts
             and any(lo[e] < c < hi[e] for c in cuts)]
        assert len(chain) <= rank([cols[e] for e in w])
        spoiled_cells[0] += len(chain)
    return out, total_charge


def random_instance(rng, partition):
    n = rng.randint(5, 11)
    k = rng.randint(1, n - 1)
    cols = [rng.randrange(1, 2 ** k) for _ in range(n)]
    order = list(range(n))
    rng.shuffle(order)
    pos = {e: p for p, e in enumerate(order)}
    npts = rng.randint(0, min(4, n - 1))
    points = sorted(rng.sample(range(n), npts), key=pos.get)
    bounds = [-1] + [pos[p] for p in points] + [n]
    keep = [0] + [j for j in range(1, len(bounds) - 1)
                  if rng.random() < 0.6] + [len(bounds) - 1]
    lo, hi = {}, {}
    for e in range(n):
        if e in points:
            continue
        a = max(j for j, b in enumerate(bounds) if b < pos[e])
        b = a + 1
        if partition:
            a = max(j for j in keep if j <= a)
            b = min(j for j in keep if j >= b)
        else:
            a = rng.randint(0, a)
            b = rng.randint(b, len(bounds) - 1)
        lo[e], hi[e] = bounds[a], bounds[b]
    return cols, pos, points, lo, hi


def main(seed, trials):
    rng = random.Random(seed)
    stats = dict(labels=0, undecided=0, in_cell=0, undecided_outside_cell=0,
                 partition_undecided=0)
    for t in range(trials):
        partition = t % 2 == 0
        cols, pos, points, lo, hi = random_instance(rng, partition)
        out, total_charge = analyse(cols, pos, points, lo, hi)
        assert total_charge == sum(v[0] for v in out.values())      # 1
        for i, (und, in_cell, in_star) in out.items():
            if in_cell is None:
                continue
            stats["labels"] += 1
            stats["undecided"] += und
            stats["in_cell"] += in_cell
            if partition:
                assert und == int(in_cell)                           # 2
                stats["partition_undecided"] += und
            if und:
                assert in_star                                       # 3
                if not in_cell:
                    stats["undecided_outside_cell"] += 1
    print(f"seed {seed}: {trials} instances, {stats}, "
          f"spoiled cells in disjoint families {spoiled_cells[0]}")

    # 4. obstruction. True order: w, c0, s parallel copies of w, c1.
    # c0 and c1 are chain points; the copies share the cell (c0, c1);
    # w has the whole line as its bracket.
    s = 12
    n = s + 3
    cols = [1, 2] + [1] * s + [4]
    pos = {e: e for e in range(n)}
    points = [1, n - 1]
    lo = {e: 1 for e in range(2, n - 1)}
    hi = {e: n - 1 for e in range(2, n - 1)}
    lo[0], hi[0] = -1, n
    out, _ = analyse(cols, pos, points, lo, hi)
    und = sum(v[0] for i, v in out.items() if i != 0)
    cell = sum(1 for i, v in out.items() if i != 0 and v[1])
    print(f"obstruction, {s} copies: undecided copies {und}, "
          f"copies with true threshold in own bracket {cell}")
    hi[0] = 1
    out, _ = analyse(cols, pos, points, lo, hi)
    und = sum(v[0] for i, v in out.items() if i != 0)
    print(f"same with w's bracket narrowed to its cell: undecided {und}")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1,
         int(sys.argv[2]) if len(sys.argv) > 2 else 4000)
