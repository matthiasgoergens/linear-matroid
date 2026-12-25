"""Compare rank-ordered component growth with the laminar rank optimum."""
from check_quota_forest import best_laminar
from check_quota_schedule import binary
from itertools import combinations
from random import Random


def compatible(r, rows):
    blocks = []
    for c in sorted(rows, key=r.__getitem__):
        b = c
        for a in blocks:
            if c & a:
                b |= a
        if r[b] != r[c]:
            return False
        blocks = [a for a in blocks if not a & c] + [b]
    return True


def bridge(length):
    r = binary([1]*(length+1)+[2, 3, 4, 5])
    rows = [1 | (3 << (length+1)), (1 << length) | (12 << (length+1))]
    rows += [3 << i for i in range(length)]
    assert not compatible(r, rows)
    assert all(compatible(r, rows[:i]+rows[i+1:]) for i in range(len(rows)))


if __name__ == '__main__':
    rng = Random(314)
    tests = 0
    for _ in range(45):
        r = binary([rng.randrange(8) for _ in range(6)])
        circuits = [a for a in range(1, len(r)) if r[a]+1 == a.bit_count()
                    and all(r[a ^ (1 << x)] == r[a] for x in range(6) if a >> x & 1)]
        for k in range(1, min(4, len(circuits))+1):
            for rows in combinations(circuits, k):
                assert compatible(r, rows) == (best_laminar(r, rows) == 0)
                tests += 1
    for length in range(1, 9):
        bridge(length)
    print(tests, 'families and eight minimal bridges passed')
