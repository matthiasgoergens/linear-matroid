"""Gap profile and the pruned median split.

For a label e at position pos(e) of the weight order let K(e) be the
position of its *partner*:
  e outside the optimum G: the heaviest other label of the fundamental
      circuit C(G, e)   (K(e) < pos(e));
  e inside G: the lightest other label of the fundamental cocircuit
      D(G, e)           (K(e) > pos(e); infinite for a coloop).
The gap is |pos(e) - K(e)|.

Claim checked here: for nested interval cells, e is alive (neither loop
nor coloop of its cell minor) exactly when pos(e) and K(e) lie in the
same cell.

Also run: the pruned median split (split every connected alive
component at its own median, restrict the light half, contract it for
the heavy half, discard loops and coloops), counting one unit per label
per split, and the errors of a public-order guess when stopped early.
"""
import math
import random
import sys

from explore_predict_alive import (alive_binary, band, blocks, local_shuffle,
                                   randbin, reduce)


def eliminate(items):
    """items: list of vectors.  Returns (inbasis flags, circuit masks for the
    non-basis non-loop items as bitmasks over item indices, loops)."""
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


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def gaps(vecs, order):
    n = len(order)
    items = [vecs[x] for x in order]
    inb, circ = eliminate(items)
    K = [None] * n
    for f, mask in circ.items():
        mx = -1
        for k in bits(mask):
            if k == f:
                continue
            if k > mx:
                mx = k
            if K[k] is None or f < K[k]:
                # f is in the fundamental cocircuit of basis label k
                K[k] = f
        K[f] = mx
    for k in range(n):
        if items[k] == 0:
            K[k] = None  # loop
    return inb, K


def components(items):
    """Alive components of the matroid of `items` (list of vectors):
    returns (list of lists of indices, inbasis)."""
    inb, circ = eliminate(items)
    parent = list(range(len(items)))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    touched = 0
    for f, mask in circ.items():
        touched |= mask
        for k in bits(mask):
            parent[find(k)] = find(f)
    groups = {}
    for k in bits(touched):
        groups.setdefault(find(k), []).append(k)
    return list(groups.values()), inb


def split_profile(vecs, order, truth):
    """Level by level: (alive labels, labels in components > 32, errors of a
    public guess if we stop here).  truth[i] = optimum flag by position."""
    level = [[(k, vecs[x], x) for k, x in enumerate(order)]]
    out = []
    while True:
        nxt = []
        alive = 0
        big = 0
        err = 0
        for sub in level:
            comps, _ = components([t[1] for t in sub])
            for comp in comps:
                comp.sort()
                part = [sub[k] for k in comp]
                m = len(part)
                alive += m
                if m > 32:
                    big += m
                # public guess: greedy in label-name order
                byname = sorted(part, key=lambda t: t[2])
                gin, _ = eliminate([t[1] for t in byname])
                for t, g in zip(byname, gin):
                    if g != truth[t[0]]:
                        err += 1
                half = m // 2
                light = part[:half]
                heavy = part[half:]
                basis = {}
                for t in light:
                    v = reduce(t[1], basis)
                    if v:
                        basis[v.bit_length() - 1] = v
                nxt.append(light)
                nxt.append([(t[0], reduce(t[1], basis), t[2]) for t in heavy])
        out.append((alive, big, err))
        if alive == 0 or len(out) > 40:
            return out
        level = nxt


def lowhigh(n, rho, rng):
    """Half the labels dense of rank rho, half of corank rho (dual shape)."""
    m = n // 2
    vecs = [rng.getrandbits(rho) | 1 for _ in range(m)]
    base = rho
    r2 = m - rho
    for i in range(r2):
        vecs.append(1 << (base + i))
    for i in range(rho):
        vecs.append((rng.getrandbits(r2) | 1) << base)
    return vecs


def mixed_order(n, rng):
    """Aligned order whose shuffle radius is 2^(2^i) on the i-th stretch."""
    radii = [2, 4, 16, 256]
    keys = []
    for i in range(n):
        rad = radii[(i * len(radii)) // n]
        keys.append(i + rng.uniform(0, rad))
    return sorted(range(n), key=lambda i: keys[i])


def report(name, vecs, order):
    n = len(order)
    inb, K = gaps(vecs, order)
    # identity check against the minor computation
    ok = True
    for j in (1, 3, 5, 7):
        cells = 1 << j
        same = 0
        for k in range(n):
            if K[k] is None or K[k] < 0:
                continue
            if (k * cells) // n == (K[k] * cells) // n:
                same += 1
        a, _ = alive_binary(vecs, order, j)
        if a != same:
            ok = False
    hist = {}
    logsum = 0.0
    for k in range(n):
        if K[k] is None or K[k] < 0:
            continue
        d = abs(K[k] - k)
        b = d.bit_length() - 1
        hist[b] = hist.get(b, 0) + 1
        logsum += math.log2(n / d)
    prof = split_profile(vecs, order, inb)
    cost = sum(p[0] for p in prof)
    print(name)
    print("  gap identity holds at j=1,3,5,7:", ok)
    print("  gap histogram (floor log2 gap: count):",
          " ".join("%d:%d" % (b, hist[b]) for b in sorted(hist)))
    print("  sum log2(n/gap) / n = %.2f    split cost / n = %.2f   levels = %d"
          % (logsum / n, cost / n, len(prof)))
    print("  per level alive(big)[errors of public guess]:",
          " ".join("%d(%d)[%d]" % p for p in prof[:12]))


def main():
    rng = random.Random(7)
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 2048
    print("n =", n)

    def rnd():
        o = list(range(n))
        rng.shuffle(o)
        return o
    report("random binary rank n/2, random order", randbin(n, rng), rnd())
    v = blocks(n, 64, rng)
    report("blocks s=64, random order", v, rnd())
    report("blocks s=64, block-aligned order", v, local_shuffle(n, 64, rng))
    v = band(n, 2, rng)
    report("band w=2, random order", v, rnd())
    report("band w=2, aligned, shuffle 16", v, local_shuffle(n, 16, rng))
    report("band w=2, aligned, radii 2,4,16,256 by stretch", v, mixed_order(n, rng))
    v = band(n, 16, rng)
    report("band w=16, random order", v, rnd())
    report("band w=16, aligned, shuffle 128", v, local_shuffle(n, 128, rng))
    v = lowhigh(n, 16, rng)
    report("low rank 16 + low corank 16, random order", v, rnd())
    # adversarial order on a random binary matroid: sort labels by name
    v = randbin(n, rng)
    report("random binary, identity order (basis first)", v, list(range(n)))
    report("random binary, basis last", v, list(range(n - 1, -1, -1)))
    inter = []
    for i in range(n // 2):
        inter.append(i)
        inter.append(n // 2 + i)
    report("random binary, basis and rest interleaved", v, inter)


if __name__ == "__main__":
    main()
