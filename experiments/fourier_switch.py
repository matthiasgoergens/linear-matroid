"""Binary rank checks for shifted pairings over the ternary Fourier group.

Write each F4 coordinate in the binary basis (1, w), with w^2 = 1+w.
Each Fourier column supplies one binary column. Each switch supplies two.
"""
from itertools import product


def rank(columns):
    pivots = {}
    for x in columns:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def dot(a, i):
    return sum(x*y for x, y in zip(a, i)) % 3


def check(d):
    group = list(product(range(3), repeat=d))
    n = len(group)
    powers = (1, 2, 3)  # 1, w, 1+w

    def coordinate(k, p):
        return powers[p % 3] << (2*k)

    left = {i: sum(coordinate(k, dot(a, i)) for k, a in enumerate(group))
            for i in group}
    right = {i: v << (2*n) for i, v in left.items()}
    switches = {(a, p): [coordinate(k, j) | coordinate(n+k, p+j) for j in (0, 1)]
                for k, a in enumerate(group) for p in range(3)}
    for s in group:
        contracted = [v for a in group for v in switches[a, dot(a, s)]]
        base = rank(contracted)
        assert base == 2*n
        assert rank(contracted + list(left.values())) == base + n
        for i in group:
            target = tuple((x+y) % 3 for x, y in zip(i, s))
            assert rank(contracted + [right[target]]) == base + 1
            assert rank(contracted + [left[i], right[target]]) == base + 1
    print(f'd={d}: {n} shifts, {n*n} parallel pairs, contracted rank {2*n}, left rank {n}')


if __name__ == '__main__':
    for dimension in (1, 2, 3):
        check(dimension)
