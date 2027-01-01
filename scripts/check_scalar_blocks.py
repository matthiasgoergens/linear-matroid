"""Exhaustive scalar block check on U(2,4) over GF(8)."""
from itertools import permutations


def times_x(a):
    return (a << 1) ^ (0b1011 if a & 4 else 0)


def greedy(columns):
    pivots = {}
    chosen = []
    for v in columns:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
        chosen.append(bool(v))
    return chosen


def blocks(twist):
    std = (1, 2, 4)
    # Nonbasis vectors (1,1), (1,x) in GF(8)^2.
    axes = [list(std), [a << 3 for a in std]]
    T = [a ^ std[(i + 1) % 3] ^ (4 if i == 0 else 0)
         for i, a in enumerate(std)]
    return axes + [[a | (a << 3) for a in (T if twist else std)],
                   [a | (times_x(a) << 3) for a in std]]


def check():
    for twist in (False, True):
        groups = blocks(twist)
        cols = sum(groups, [])
        for mask in range(1, 2**12 - 1):
            selected = [v for j, v in enumerate(cols) if mask >> j & 1]
            assert 2*sum(greedy(selected)) > len(selected)
        for perm in permutations(groups):
            assert greedy(sum(perm, [])) == [True]*6 + [False]*6
    # With a representation over GF(2), an untwisted lift splits.
    groups = [[1 << i for i in range(3)]]*2
    assert 2*sum(greedy([g[0] for g in groups])) == 2
    groups[1] = [7, 6, 5]
    for mask in range(1, 63):
        selected = [v for j, v in enumerate(sum(groups, [])) if mask >> j & 1]
        assert 2*sum(greedy(selected)) > len(selected)
    print("Checked all proper nonempty subsets and all 24 orders for both U(2,4) lifts.")
    print("Checked the untwisted obstruction and all 62 subsets after twisting U(1,2).")


if __name__ == "__main__":
    check()
