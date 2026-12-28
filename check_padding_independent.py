#!/usr/bin/env python3
"""Independent check of Codex's shared padding construction.

Written from the text of SHARED_PADDING.md only.  For a random binary
matroid M on n labels and an integer t it builds the free product

    C (free, 4n cheap labels) * [M + M*] * ... * [M + M*] (t packets) * D (rank 0, 4n labels)

with the rank rule  a' = min(a + |Y|, b + s(Y))  for appending a factor,
and tests the listed properties:

  1. the rank function is submodular, monotone, unit-increasing (sampled);
  2. greedy in the stated order returns C, and in every packet the
     optimum of M and the complement of that optimum in the dual copy;
  3. every prefix P of that order has 0 <= 2 r(P) - |P| <= 5n;
  4. every cut X has connectivity >= min(4n, |X|, N - |X|) (sampled,
     including small and adversarially chosen X);
  5. the matroid is isomorphic to its dual under: swap C and D, reverse
     the packets, swap the two summands of each packet (sampled sets);
  6. halves satisfying the counting condition are bases, and the
     frequency with which a uniform random half is a basis.

Usage: check_padding_independent.py [n] [t] [samples] [seed]
"""
import random
import sys


def brank(vs):
    basis = []
    for v in vs:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    t = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    samples = int(sys.argv[3]) if len(sys.argv) > 3 else 4000
    rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    while True:
        R = rng.randrange(1, n)
        vecs = [rng.randrange(0, 1 << R) for _ in range(n)]
        if brank(vecs) == R:
            break
    order = list(range(n))
    rng.shuffle(order)          # true price order of M
    pos = {e: i for i, e in enumerate(order)}

    def rM(Y):
        return brank([vecs[e] for e in Y])

    def rMd(Y):
        rest = [e for e in range(n) if e not in Y]
        return len(Y) + rM(rest) - R

    k = 4 * n
    # factors: (kind, labels); labels are (factor index, part, element)
    factors = [("free", [(0, "c", i) for i in range(k)])]
    for j in range(t):
        factors.append(("packet", [(j + 1, "m", e) for e in order] +
                        [(j + 1, "d", e) for e in reversed(order)]))
    factors.append(("zero", [(t + 1, "z", i) for i in range(k)]))
    ground = [x for _, labs in factors for x in labs]
    N = len(ground)
    assert N == 2 * (t + 4) * n
    full = {"free": k, "packet": n, "zero": 0}

    def local(kind, Y):
        if kind == "free":
            return len(Y)
        if kind == "zero":
            return 0
        return rM({e for _, p, e in Y if p == "m"}) + rMd({e for _, p, e in Y if p == "d"})

    def rank(Y):
        Y = set(Y)
        a = b = 0
        for idx, (kind, labs) in enumerate(factors):
            part = [x for x in labs if x in Y]
            a = min(a + len(part), b + local(kind, part))
            b += full[kind]
        return a

    total = rank(ground)
    assert total == N // 2, (total, N)

    # 1. matroid axioms, sampled
    for _ in range(samples):
        A = {x for x in ground if rng.random() < rng.random()}
        B = {x for x in ground if rng.random() < rng.random()}
        assert rank(A | B) + rank(A & B) <= rank(A) + rank(B)
        x = rng.choice(ground)
        assert rank(A) <= rank(A | {x}) <= rank(A) + 1

    # 2 and 3. greedy and prefixes
    G = [e for i, e in enumerate(order) if rM(order[:i + 1]) > rM(order[:i])]
    win = set()
    pre = []
    worst = (0, 0)
    for x in ground:
        before = rank(pre)
        pre.append(x)
        after = rank(pre)
        if after > before:
            win.add(x)
        excess = 2 * after - len(pre)
        assert 0 <= excess <= 5 * n, excess
        worst = (min(worst[0], excess), max(worst[1], excess))
    want = {x for x in ground if x[1] == "c"}
    for j in range(1, t + 1):
        want |= {(j, "m", e) for e in G} | {(j, "d", e) for e in range(n) if e not in G}
    assert win == want
    print("N = %d, rank %d; greedy answer as claimed; prefix excess 2r(P)-|P| ranges over [%d, %d], limit %d"
          % (N, total, worst[0], worst[1], 5 * n))

    # 4. connectivity
    low = None
    def conn(X):
        nonlocal low
        X = set(X)
        lam = rank(X) + rank([x for x in ground if x not in X]) - total
        bound = min(4 * n, len(X), N - len(X))
        assert lam >= bound, (lam, bound, sorted(X))
        if low is None or lam - bound < low:
            low = lam - bound
    for _ in range(samples):
        size = rng.randrange(1, N)
        conn(rng.sample(ground, size))
    for _ in range(samples):            # contiguous pieces, single factors, small sets
        i = rng.randrange(N)
        j = rng.randrange(i + 1, N + 1)
        conn(ground[i:j])
        conn(rng.sample(ground, rng.randrange(1, min(N, 4 * n + 3))))
    for _, labs in factors:
        conn(labs)
    print("connectivity bound holds on %d sampled cuts; smallest slack %d" % (3 * samples + len(factors), low))

    # 5. self-duality
    def phi(x):
        j, p, e = x
        if p == "c":
            return (t + 1, "z", e)
        if p == "z":
            return (0, "c", e)
        return (t + 1 - j, "d" if p == "m" else "m", e)
    for _ in range(samples):
        Y = {x for x in ground if rng.random() < rng.random()}
        dual = len(Y) + rank([x for x in ground if x not in Y]) - total
        assert dual == rank({phi(x) for x in Y})
    print("dual rank equals rank of the mirrored set on %d sampled sets" % samples)

    # 6. halves
    good = cond = cond_ok = 0
    for _ in range(samples):
        H = set(rng.sample(ground, N // 2))
        is_basis = rank(H) == total
        good += is_basis
        u = sum(1 for x in H if x[1] == "c")
        ok = True
        for j in range(t):
            if u + n > k + j * n:
                ok = False
            u += sum(1 for x in H if x[0] == j + 1)
        if ok:
            cond += 1
            cond_ok += is_basis
    assert cond == cond_ok
    print("uniform random halves that are bases: %d of %d; all %d halves meeting the counting condition are bases"
          % (good, samples, cond))


if __name__ == "__main__":
    main()
