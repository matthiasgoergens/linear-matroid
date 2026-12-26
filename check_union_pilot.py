"""Exhaust independent samples for unions of identical binary matroids.

Label indices are in increasing weight order. All expectation tests use
integer numerators, with denominators 4^n for samples and 4^d for loads.
"""
from math import comb
from random import Random


def binary_ranks(columns):
    """Gaussian elimination on each subset of the labelled columns."""
    ranks = []
    for s in range(1 << len(columns)):
        pivots = {}
        while s:
            x = columns[s.bit_length() - 1]
            s ^= 1 << (s.bit_length() - 1)
            while x and x.bit_length() in pivots:
                x ^= pivots[x.bit_length()]
            if x:
                pivots[x.bit_length()] = x
        ranks.append(len(pivots))
    return ranks


def answers(ranks, d):
    """Union rank on S is min over T contained in S of d*r(T)+|S-T|.

    Start with T=S. A proper T omits some i, so it suffices to try
    removing one bit and using the already minimised rank on S-i.
    """
    costs = [0] * len(ranks)
    greedy = [0] * len(ranks)
    for s in range(1, len(ranks)):
        cost = d * ranks[s]
        remaining = s
        while remaining:
            bit = remaining & -remaining
            cost = min(cost, costs[s ^ bit] + 1)
            remaining ^= bit
        costs[s] = cost
        last = 1 << (s.bit_length() - 1)
        prev = s ^ last
        assert 0 <= cost - costs[prev] <= 1
        greedy[s] = greedy[prev] | (last if cost > costs[prev] else 0)
    return greedy


def check(columns):
    ranks = binary_ranks(columns)
    opt = [answers(ranks, d) for d in range(9)]
    n = len(columns)
    count = 0
    for d in range(1, len(opt)):
        g = opt[d][-1]
        for k in range(d + 1):
            # Group errors by sample size, then apply three probability laws.
            losses = [0] * (n + 1)
            gains = [0] * (n + 1)
            for s, b in enumerate(opt[k]):
                assert b & ~s == 0
                losses[s.bit_count()] += (g & s & ~b).bit_count()
                gains[s.bit_count()] += (b & ~g).bit_count()
            count += len(ranks)
            for a in (1, 2, 3):
                def mass(i, m):
                    return a**i * (4 - a)**(m - i)

                lost = sum(x * mass(i, n) for i, x in enumerate(losses))
                gained = sum(x * mass(i, n) for i, x in enumerate(gains))
                load = [comb(d, i) * mass(i, d) for i in range(d + 1)]
                excess = sum(load[i] * (i - k) for i in range(k + 1, d + 1))
                deficit = sum(load[i] * (k - i) for i in range(k))
                scale = d * 4**d
                factor = g.bit_count() * 4**n
                info = (columns, d, k, a)
                assert scale * (lost + gained) <= factor * (excess + deficit), info
                assert scale * lost <= factor * excess, info
                assert scale * gained <= factor * deficit, info
    return count


def main():
    rng = Random(1023)
    cases = [[1] * n for n in range(1, 11)]
    cases += [[0, 0, 0], [1, 2, 3] * 3, [1, 2, 4, 3, 5, 6, 7]]
    for _ in range(500):
        h = rng.randint(1, 5)
        pool = [rng.randrange(1 << h) for _ in range(rng.randint(1, 8))]
        cases.append([rng.choice(pool) for _ in range(rng.randint(1, 10))])
    samples = sum(check(columns) for columns in cases)
    print(f"{len(cases)} instances, {samples} samples passed at each of three rates")


def mixed():
    """Test two distinct operands. Minimise each directional bound
    independently over all possible splits of the winning labels."""
    rng = Random(8821)
    tests = 0
    for _ in range(600):
        n = rng.randrange(2, 10)
        ranks = [binary_ranks([rng.randrange(4) for _ in range(n)]) for _ in range(2)]
        d = [rng.randrange(1, 6) for _ in ranks]
        k = [rng.randrange(x+1) for x in d]
        def combine(m):
            return answers([m[0]*x + m[1]*y for x, y in zip(*ranks)], 1)
        g = combine(d)[-1]
        left, right = [answers(r, m) for r, m in zip(ranks, d)]
        loads = {s.bit_count() for s in range(1 << n)
                 if s & ~g == 0 and left[s] == s and right[g ^ s] == g ^ s}
        assert loads
        opt = combine(k)
        lost = sum((g & s & ~b).bit_count() for s, b in enumerate(opt))
        gained = sum((b & ~g).bit_count() for b in opt)
        for sign, errors in [(1, lost), (-1, gained)]:
            unit = [sum(comb(m, i) * max(0, sign*(i-j)) for i in range(m+1))
                    for m, j in zip(d, k)]
            a, b = [m * (1 << m) for m in d]
            bill = min(t * unit[0] * b + (g.bit_count()-t) * unit[1] * a for t in loads)
            assert errors * a * b <= bill * (1 << n)
        tests += len(opt)
    print(f"600 mixed instances, {tests} fair samples passed")


if __name__ == "__main__":
    main()
    mixed()
