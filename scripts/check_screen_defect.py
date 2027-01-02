"""Binary example in SCREEN_DEFECT.md. Check a superset of each dense pool."""
from itertools import combinations


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            bit = x.bit_length()
            if bit not in basis:
                basis[bit] = x
                break
            x ^= basis[bit]
    return len(basis)


def core(rows, visible):
    keys = {x: x & visible for x in rows if (x & visible).bit_count() == 2}
    while True:
        neighbours = {}
        for k in set(keys.values()):
            a = k & -k
            b = k ^ a
            neighbours[a] = neighbours.get(a, 0) | b
            neighbours[b] = neighbours.get(b, 0) | a
        prune = sum(a for a, ns in neighbours.items() if ns.bit_count() < 3)
        if not prune:
            return keys
        keys = {x: k for x, k in keys.items() if not k & prune}


def check(s):
    # Include all spacers. This only adds path edges, and no extra
    # row has a spacer. Check rank even after removing all spacers.
    special = [1 << (2*i) for i in range(2*s)]
    pairs = [a | b for a, b in zip(special[::2], special[1::2])]
    extra = [a | b for a, b in combinations(pairs, 2)]
    path = [1] + [3 << i for i in range(4*s-1)]
    largest = 0
    for mask in range(1 << (2*s)):
        p = sum(a for i, a in enumerate(special) if mask >> i & 1)
        pool = core(path + extra, p | (sum(special) << 1))
        assert not pool.keys() & set(path)
        assert rank(pool) == rank(x & p for x in pool)
        largest = max(largest, len(pool))
    assert largest == len(extra)
    print(s, 4**s, largest)


if __name__ == '__main__':
    for size in range(5, 9):
        check(size)
