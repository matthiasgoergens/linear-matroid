"""Check the priority DP against exhaustive search and test the binary example."""
from functools import cache
from itertools import permutations
from random import Random


def priority(steps, n):
    """Return minimum changes and one priority order. Slots run from 0 to n-1."""
    @cache
    def solve(a, b):
        if a > b:
            return 0, ()
        choices = []
        for j in range(a, b + 1):
            left, x = solve(a, j - 1)
            right, y = solve(j + 1, b)
            here = sum(a <= l <= j <= u <= b and not (v <= j <= w)
                       for l, u, v, w in steps)
            choices.append((left + right + here, (j,) + x + y))
        return min(choices)

    return solve(0, n - 1)


def switches(steps, order):
    def first(a, b):
        return next(x for x in order if a <= x <= b)
    return sum(first(l, u) != first(v, w) for l, u, v, w in steps)


def binary(r, n, rng):
    m = 2 * r + 2
    pool = {tuple(sorted(rng.sample(range(n), m))) for _ in range(160)}
    for _ in range(80):
        both = sorted(rng.sample(range(n), 2*m))
        pool.update([tuple(both[::2]), tuple(both[1::2])])
    tuples = sorted(pool, key=lambda x: (x[r], x))
    # Add twins to exercise the tie convention.
    tuples = [x for x in tuples for _ in range(rng.randrange(1, 4))]
    cols = []
    edges = strict = 0
    for i, x in enumerate(tuples):
        col = 1 << i
        for j in range(i):
            y = tuples[j]
            if x != y and not (
                all(a < b for a, b in zip(y, x))
                and all(a < b for a, b in zip(x, y[1:]))
            ):
                continue
            col |= 1 << j
            edges += 1
            strict += x != y
            for k in range(1, r + 1):
                assert y[k-1] <= x[k] <= x[-1-k] <= y[-k]
                assert x[k-1] <= y[k] <= y[-1-k] <= x[-k]
            assert y[r] <= x[r] <= y[r+1]
        cols.append(col)
    assert strict
    for _ in range(10):
        basis = {}
        for i, col in enumerate(cols):
            pair = [col, 1 << i]
            rng.shuffle(pair)
            for pos, vector in enumerate(pair):
                while vector and (lead := vector.bit_length()) in basis:
                    vector ^= basis[lead]
                assert bool(vector) == (pos == 0)
                if vector:
                    basis[vector.bit_length()] = vector
    return len(cols), edges


if __name__ == "__main__":
    rng = Random(271828)
    for n in range(1, 8):
        for _ in range(12):
            steps = [sorted(rng.choices(range(n), k=4)) for _ in range(12)]
            steps = [(a, d, b, c) for a, b, c, d in steps]
            best, order = priority(steps, n)
            assert switches(steps, order) == best
            assert best == min(switches(steps, x) for x in permutations(range(n)))
    print("84 priority instances agree with exhaustive search")
    for r in range(1, 5):
        pairs, edges = binary(r, 4*r + 9, rng)
        print(f"radius {r}: {pairs} pairs, {edges} off-diagonal exchanges")
