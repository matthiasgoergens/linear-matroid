"""Test of a candidate answer to Codex's question in FOR_CLAUDE.md
("Guessing outside winners"): a prior whose minimum basis has entropy
deficit O(log n) but where F(R) for the product exterior R is linearly
far from Y, because the internal order on A encodes Z.

Matroid: columns of a matrix over GF(P).
  B   = unit vectors e_0 .. e_{b-1}                    (a basis)
  A1  = h = b/2 random dense vectors a_0 .. a_{h-1}
  A2  = v_i = a_i + e_{x_i},  x_i = i  (distinct coordinates of B)
Prior: Z uniform among h-subsets of B.  Global order: Z, then A in the
order sigma(Z) below, then B - Z.  Minimum basis is Z + A1.
  sigma(Z): for i = 0..h-1: a_i, then v_i if x_i in Z; finally the
            other v_i.
F(X) = greedy on A in order sigma after contracting X (dropping the
coordinates in X).
"""
import random
import sys

P = (1 << 31) - 1


def greedy(vectors, coords):
    """Winners of greedy over the vectors restricted to coords."""
    pivots = {}  # pivot position -> reduced row
    winners = []
    for name, vec in vectors:
        row = [vec[c] for c in coords]
        for pos, prow in pivots.items():
            if row[pos]:
                f = row[pos]
                row = [(x - f * y) % P for x, y in zip(row, prow)]
        lead = next((k for k, x in enumerate(row) if x), None)
        if lead is None:
            continue
        inv = pow(row[lead], P - 2, P)
        row = [x * inv % P for x in row]
        for pos in list(pivots):
            prow = pivots[pos]
            if prow[lead]:
                f = prow[lead]
                pivots[pos] = [(x - f * y) % P for x, y in zip(prow, row)]
        pivots[lead] = row
        winners.append(name)
    return set(winners)


def trial(b, rng):
    h = b // 2
    a = [[rng.randrange(1, P) for _ in range(b)] for _ in range(h)]
    v = []
    for i in range(h):
        row = list(a[i])
        row[i] = (row[i] + 1) % P
        v.append(row)
    z = set(rng.sample(range(b), h))
    sigma = []
    late = []
    for i in range(h):
        sigma.append((("a", i), a[i]))
        if i in z:
            sigma.append((("v", i), v[i]))
        else:
            late.append((("v", i), v[i]))
    sigma += late
    y = {("a", i) for i in range(h)}
    truth = greedy(sigma, [c for c in range(b) if c not in z])
    assert truth == y, "F(Z) must equal Y"
    r = {c for c in range(b) if rng.random() < 0.5}
    guess = greedy(sigma, [c for c in range(b) if c not in r])
    return len(guess ^ y), len(r ^ z)


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    for b in (16, 32, 64, 128):
        errs = [trial(b, rng) for _ in range(40 if b < 128 else 12)]
        e = [x for x, _ in errs]
        print(f"b={b:4d} n={2*b:4d}  error/n: min {min(e)/(2*b):.3f} "
              f"mean {sum(e)/len(e)/(2*b):.3f} max {max(e)/(2*b):.3f}")


if __name__ == "__main__":
    main()
