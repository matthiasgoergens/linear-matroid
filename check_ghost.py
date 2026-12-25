"""Brute-force check of the ghost lemma on random binary matroids.

For a matroid N on X with a strict order and any subset Gh of X:
  G1 = greedy(N \\ Gh)        (ghosts deleted)
  G2 = greedy(N / Gh)         (ghosts contracted), on X - Gh
Claims:
  (a) G2 <= G & (X-Gh) <= G1
  (b) |G1 - G2| = lambda(Gh) = r(Gh) + r(X-Gh) - r(X)
  (c) G = G2 + greedy( (N / G2) | (Gh + (G1 - G2)) )
  (d) G = greedy(N | (G1 + Gh))
  (e) G2 = greedy((N / Gh) | G1)
"""
import itertools
import random
import sys


def rank(vecs):
    basis = []
    for v in vecs:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def greedy(order, vec, contracted=()):
    """Greedy basis of (M / contracted) restricted to `order`, in that order."""
    span = [vec[c] for c in contracted]
    base = rank(span)
    out = []
    cur = list(span)
    r = base
    for x in order:
        if rank(cur + [vec[x]]) > r:
            cur.append(vec[x])
            r += 1
            out.append(x)
    return set(out)


def main(seed, trials):
    rng = random.Random(seed)
    checked = 0
    for _ in range(trials):
        n = rng.randint(3, 9)
        d = rng.randint(1, 5)
        vec = [rng.randrange(1 << d) for _ in range(n)]
        order = list(range(n))
        rng.shuffle(order)
        G = greedy(order, vec)
        for k in range(0, n + 1):
            for Gh in itertools.combinations(range(n), k):
                Gh = set(Gh)
                rest = [x for x in order if x not in Gh]
                G1 = greedy(rest, vec)
                G2 = greedy(rest, vec, contracted=sorted(Gh))
                lam = (rank([vec[x] for x in Gh]) + rank([vec[x] for x in rest])
                       - rank(vec))
                assert G2 <= (G - Gh) <= G1, "a"
                assert len(G1 - G2) == lam, "b"
                K0 = G1 - G2
                res = [x for x in order if x in Gh or x in K0]
                Gres = greedy(res, vec, contracted=sorted(G2))
                assert G == G2 | Gres, "c"
                assert G == greedy([x for x in order if x in G1 or x in Gh], vec), "d"
                assert G2 == greedy([x for x in rest if x in G1], vec,
                                    contracted=sorted(Gh)), "e"
                assert len(res) <= 2 * len(Gh), "size"
                checked += 1
    print("seed", seed, "instances", trials, "ghost sets checked", checked, "all claims held")


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
