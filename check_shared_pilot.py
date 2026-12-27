"""Test the pilot list on arbitrary subspace costs, using only span reports."""
from random import Random
from itertools import combinations

rng = Random(873)


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def union(l):
    out = 0
    for x in l:
        out |= x
    return out


def check():
    cols = {1 << i: rng.randrange(1, 1 << 14) for i in range(30)}
    rows = {1 << i: rng.getrandbits(30) & rng.getrandbits(30) & rng.getrandbits(30)
            for i in range(12)}

    def cells(p):
        return union(rows[i] for i in bits(p))

    def basis(x):
        b, out = {}, 0
        for i in bits(x):
            v = cols[i]
            while v:
                j = v.bit_length()
                if j not in b:
                    b[j] = v
                    out |= i
                    break
                v ^= b[j]
        return out

    def rank(p):
        return basis(cells(p)).bit_count()

    d, h = rng.randrange(1, 4), rng.randrange(4)
    full = 255
    seen = {}

    def visit(p):
        if p in seen:
            return
        # The menu only sees reported cells, with arbitrary overlapping owners.
        sample = basis(cells(p))
        seen[p] = sample.bit_count()
        if (full ^ p).bit_count() == d:
            return
        used = 0
        for i in rng.sample(list(bits(p)), p.bit_count()):
            owned = sample & rows[i] & ~used
            used |= owned
            if owned.bit_count() > h:
                visit(p ^ i)
        assert used == sample

    visit(full)
    count = 0
    for j in range(d + 1):
        for omit in combinations(bits(full), j):
            a = full ^ union(omit)
            ra = rank(a)
            p = next(p for p in seen if a & ~p == 0 and seen[p] <= ra + d*h)
            for u in range(16):
                assert rank(p | u << 8) - seen[p] <= rank(a | u << 8) - ra
                count += 1
    return count


if __name__ == "__main__":
    print(sum(check() for _ in range(300)), "extensions passed")
