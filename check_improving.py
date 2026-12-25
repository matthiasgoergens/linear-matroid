"""Size of the improving graph H for reference bases on balanced random
binary matroids. Labels 0..n-1, weight = position in a random order.
H joins b in B to x outside B when B-b+x is a basis and x is cheaper.
"""
import random
import sys


def reduce_against(basis, v):
    """basis: list of (pivot_bit, vector, combo). Return (residue, combo)."""
    combo = 0
    for piv, vec, cb in basis:
        if v >> piv & 1:
            v ^= vec
            combo ^= cb
    return v, combo


def greedy(cols, order):
    """Greedy basis in the given order; returns list of labels."""
    basis, chosen = [], []
    for e in order:
        v, _ = reduce_against(basis, cols[e])
        if v:
            basis.append((v.bit_length() - 1, v, 0))
            chosen.append(e)
    return chosen


def fundamental(cols, B):
    """For each x outside B, the set of b in B with B-b+x a basis."""
    basis = []
    for idx, b in enumerate(B):
        v, combo = reduce_against(basis, cols[b])
        combo ^= 1 << idx
        basis.append((v.bit_length() - 1, v, combo))
    inB = set(B)
    out = {}
    for x in range(len(cols)):
        if x in inB:
            continue
        v, combo = reduce_against(basis, cols[x])
        assert v == 0
        out[x] = [B[i] for i in range(len(B)) if combo >> i & 1]
    return out


def stats(cols, B, w):
    fc = fundamental(cols, B)
    edges, touched = 0, set()
    for x, supp in fc.items():
        imp = [b for b in supp if w[x] < w[b]]
        edges += len(imp)
        if imp:
            touched.add(x)
            touched.update(imp)
    return edges, len(touched)


def main(n, seed):
    rng = random.Random(seed)
    r = n // 2
    cols = [rng.getrandbits(r) or 1 for _ in range(n)]
    order = list(range(n))
    rng.shuffle(order)
    w = {e: p for p, e in enumerate(order)}
    opt = greedy(cols, order)
    rank = len(opt)
    # reference 1: arbitrary basis (label order)
    arb = greedy(cols, list(range(n)))
    # reference 2: optimum of a half sample, extended by the rest in
    # true order (a generous extension)
    S = [e for e in order if rng.random() < 0.5]
    rest = [e for e in order if e not in set(S)]
    samp = greedy(cols, S + rest)
    # reference 3: one pivot at the rank-th cheapest label (linear
    # selection): labels below the pivot first, in label order, then
    # the rest in label order
    low = sorted(e for e in range(n) if w[e] < rank)
    high = sorted(e for e in range(n) if w[e] >= rank)
    piv = greedy(cols, low + high)
    # reference 4: pivots at every 1/8 quantile
    eighths = sorted(range(n), key=lambda e: (w[e] * 8 // n, e))
    piv8 = greedy(cols, eighths)
    for name, B in (("arbitrary", arb), ("half sample", samp),
                    ("one pivot", piv), ("eight cells", piv8),
                    ("optimum", opt)):
        e, t = stats(cols, B, w)
        print(f"n={n} rank={rank} {name:12s}: |H|={e:7d} "
              f"|H|/n={e / n:8.1f} touched={t} "
              f"common with optimum={len(set(B) & set(opt))}")


if __name__ == "__main__":
    for n in (100, 200, 400, 800):
        main(n, int(sys.argv[1]) if len(sys.argv) > 1 else 1)
