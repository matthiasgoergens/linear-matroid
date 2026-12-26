"""Finite coupling check for a change in one row's active interval."""
from itertools import permutations, product
from math import factorial


def scan(windows, tape):
    dead = {}
    for v in tape:
        if v in dead:
            continue
        for i, interval in enumerate(windows):
            r = -i - 1
            if v == r:
                for y in interval:
                    dead.setdefault(y, r)
            elif v in interval:
                dead.setdefault(r, v)
    return dead


def check(lengths):
    windows = [range(i, i + d) for i, d in enumerate(lengths)]
    labels = [-1, -2, 0, 1, 2, 3, 4]
    n = len(labels)
    lost = [0] * 5
    early_loss = [[0] * 5 for _ in range(n)]
    trials = 0
    for tape in permutations(labels):
        dead = scan(windows, tape)
        for y in range(5):
            if y in dead:
                lost[y] += 1
                for h in range(tape.index(y) + 1, n + 1):
                    early_loss[h-1][y] += 1
        for i, d in product(range(2), (2, 4)):
            row = -i-1
            alt = windows.copy()
            alt[i] = range(i, i+d)
            new = scan(alt, tape)
            for v in tape[:tape.index(row)]:
                if v >= 0:
                    assert (v in dead) == (v in new)
            first = next(v for v in tape if v == row or v in alt[i])
            if first != row and first not in dead:
                assert new[row] == first
                trials += 1
    assert sum(lost) <= 2 * factorial(n)
    for h, counts in enumerate(early_loss, 1):
        assert all(n * a <= h * b for a, b in zip(counts, lost))
    return trials


if __name__ == "__main__":
    successes = sum(check(pair) for pair in product((2, 4), repeat=2))
    print(f"20,160 scans, 80,640 overwrites, {successes:,} forced first blockers")
