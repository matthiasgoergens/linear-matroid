"""Alive mass after j levels of exact quantile cells.

Cut the weight order into 2^j equal cells.  In cell i the minor is
(M / earlier cells) | cell i.  A label is *alive* if it is neither a loop
nor a coloop of its cell minor: only alive labels are undetermined by the
cell information.  Knowing every label's cell costs j comparisons per
label, and predicting any basis inside each cell minor leaves at most
(alive mass) errors.  We also report the alive mass that sits in
connected components larger than 32 (smaller ones can be sorted cheaply).

Binary matroids are given by column vectors (python ints); nested
matroids by suffix quotas.
"""
import random
import sys


# ---------- binary matroids ----------

def reduce(v, basis):
    """Canonical representative of v modulo span(basis): clears every
    pivot bit (not only the leading one), so the map is linear and two
    vectors in the same coset get the same representative."""
    p = v.bit_length() - 1
    while p >= 0:
        b = basis.get(p)
        if b is not None:
            v ^= b
        low = v & ((1 << p) - 1)
        p = low.bit_length() - 1
    return v


def alive_binary(vecs, order, j, small=32):
    n = len(order)
    cells = 1 << j
    prev = {}
    alive = 0
    alive_big = 0
    for c in range(cells):
        lo = c * n // cells
        hi = (c + 1) * n // cells
        cell = order[lo:hi]
        red = [reduce(vecs[x], prev) for x in cell]
        local = {}  # pivot -> (vector, mask)
        circuits = []
        for k, v in enumerate(red):
            if v == 0:
                continue  # loop
            mask = 1 << k
            while v:
                p = v.bit_length() - 1
                b = local.get(p)
                if b is None:
                    local[p] = (v, mask)
                    break
                v ^= b[0]
                mask ^= b[1]
            else:
                circuits.append(mask)
        # union-find over fundamental circuits
        parent = list(range(len(cell)))

        def find(a):
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a
        incirc = 0
        for mk in circuits:
            incirc |= mk
            first = None
            t = mk
            while t:
                low = t & -t
                k = low.bit_length() - 1
                if first is None:
                    first = k
                else:
                    parent[find(k)] = find(first)
                t ^= low
        size = {}
        t = incirc
        members = []
        while t:
            low = t & -t
            k = low.bit_length() - 1
            members.append(k)
            t ^= low
        for k in members:
            size[find(k)] = size.get(find(k), 0) + 1
        alive += len(members)
        alive_big += sum(1 for k in members if size[find(k)] > small)
        for v in red:
            v = reduce(v, prev)
            if v:
                prev[v.bit_length() - 1] = v
    return alive, alive_big


def randbin(n, rng):
    r = n // 2
    vecs = [1 << i for i in range(r)]
    vecs += [rng.getrandbits(r) | 1 for _ in range(n - r)]
    return vecs


def blocks(n, s, rng):
    """Direct sum of random binary blocks of s labels, rank s/2."""
    vecs = []
    for b in range(n // s):
        base = b * (s // 2)
        for i in range(s // 2):
            vecs.append(1 << (base + i))
        for i in range(s - s // 2):
            vecs.append((rng.getrandbits(s // 2) | 1) << base)
    return vecs


def band(n, w, rng):
    """[I | A] with column j of A supported on rows j-w..j+w; labels are
    interleaved e_0, a_0, e_1, a_1, ..."""
    r = n // 2
    vecs = []
    for jx in range(r):
        vecs.append(1 << jx)
        lo = max(0, jx - w)
        hi = min(r - 1, jx + w)
        v = (rng.getrandbits(hi - lo + 1) | 1) << lo
        vecs.append(v)
    return vecs


def local_shuffle(n, radius, rng):
    keys = [i + rng.uniform(0, radius) for i in range(n)]
    return sorted(range(n), key=lambda i: keys[i])


# ---------- nested matroids ----------

def alive_nested(home, wins, order, j, H):
    """Nested matroid: rank(A) = min over cuts c of
    (#designated winners in homes < c) + |A in homes >= c|.
    `wins[a]` is the designated number of winners of home a."""
    n = len(order)
    pre = [0] * (H + 2)
    for a in range(H):
        pre[a + 1] = pre[a] + wins[a]
    pre[H + 1] = pre[H]
    cells = 1 << j
    cnt = [0] * H  # labels of earlier cells per home
    alive = 0

    def fees(counts):
        # fee[c] for c = 0..H : pre[c] + sum_{a >= c} counts[a]
        f = [0] * (H + 1)
        suf = 0
        for c in range(H, -1, -1):
            if c < H:
                suf += counts[c]
            f[c] = pre[c] + suf
        return f
    for c in range(cells):
        lo = c * n // cells
        hi = (c + 1) * n // cells
        cell = order[lo:hi]
        cc = [0] * H
        for x in cell:
            cc[home[x]] += 1
        fC = fees(cnt)
        rC = min(fC)
        both = [cnt[a] + cc[a] for a in range(H)]
        fB = fees(both)
        rB = min(fB)
        # prefix minima to evaluate rank after adding / removing one label of home a
        # adding x at home a to C raises fee[c] for c <= a
        sufminC = [0] * (H + 2)
        sufminC[H + 1] = 10 ** 18
        for k in range(H, -1, -1):
            sufminC[k] = min(fC[k], sufminC[k + 1])
        preminC = [10 ** 18] * (H + 2)
        for k in range(H + 1):
            preminC[k + 1] = min(preminC[k], fC[k])
        sufminB = [0] * (H + 2)
        sufminB[H + 1] = 10 ** 18
        for k in range(H, -1, -1):
            sufminB[k] = min(fB[k], sufminB[k + 1])
        preminB = [10 ** 18] * (H + 2)
        for k in range(H + 1):
            preminB[k + 1] = min(preminB[k], fB[k])
        for a in range(H):
            if cc[a] == 0:
                continue
            # loop: rank(C + x) == rank(C)
            r_add = min(preminC[a + 1] + 1, sufminC[a + 1])
            loop = (r_add == rC)
            # coloop: rank(C + cell - x) == rank(C + cell) - 1
            r_del = min(preminB[a + 1] - 1, sufminB[a + 1])
            coloop = (r_del == rB - 1)
            if not loop and not coloop:
                alive += cc[a]
        cnt = both
    return alive


def main():
    rng = random.Random(1)
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 2048
    levels = [1, 2, 3, 4, 5, 6, 7, 8]
    print("n =", n, " columns: alive mass at j = 1..8 cells levels  (alive in components > 32)")

    def show(name, vecs, order):
        row = []
        for j in levels:
            a, b = alive_binary(vecs, order, j)
            row.append("%d(%d)" % (a, b))
        print("%-34s %s" % (name, " ".join(row)))

    v = randbin(n, rng)
    o = list(range(n))
    rng.shuffle(o)
    show("random binary, random order", v, o)

    for s in (8, 64):
        v = blocks(n, s, rng)
        o = list(range(n))
        rng.shuffle(o)
        show("blocks s=%d, random order" % s, v, o)
        show("blocks s=%d, block-aligned order" % s, v, local_shuffle(n, s, rng))

    for w in (2, 16):
        v = band(n, w, rng)
        o = list(range(n))
        rng.shuffle(o)
        show("band w=%d, random order" % w, v, o)
        show("band w=%d, aligned, shuffle 4w" % w, v, local_shuffle(n, 8 * w, rng))
        show("band w=%d, aligned, shuffle n/8" % w, v, local_shuffle(n, n // 8, rng))

    print()
    print("nested matroids (half of every home wins by design); alive mass at j = 1..8")
    for H in (16, 128):
        size = n // H
        home = [i // size for i in range(H * size)]
        wins = [size // 2] * H
        nn = H * size
        o = list(range(nn))
        rng.shuffle(o)
        print("%-34s %s" % ("nested H=%d, random order" % H,
              " ".join(str(alive_nested(home, wins, o, j, H)) for j in levels)))
        # later homes lighter, block aligned
        keys = [(H - 1 - home[i]) * size + rng.uniform(0, size) for i in range(nn)]
        o = sorted(range(nn), key=lambda i: keys[i])
        print("%-34s %s" % ("nested H=%d, later homes lighter" % H,
              " ".join(str(alive_nested(home, wins, o, j, H)) for j in levels)))
        keys = [home[i] * size + rng.uniform(0, size) for i in range(nn)]
        o = sorted(range(nn), key=lambda i: keys[i])
        print("%-34s %s" % ("nested H=%d, earlier homes lighter" % H,
              " ".join(str(alive_nested(home, wins, o, j, H)) for j in levels)))
        keys = [(H - 1 - home[i]) * size + rng.uniform(0, 8 * size) for i in range(nn)]
        o = sorted(range(nn), key=lambda i: keys[i])
        print("%-34s %s" % ("nested H=%d, later lighter, blur 8" % H,
              " ".join(str(alive_nested(home, wins, o, j, H)) for j in levels)))


if __name__ == "__main__":
    main()
