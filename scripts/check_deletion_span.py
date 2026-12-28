"""Check all legal prefixes for small shared conditional rank queries."""
from random import Random
from functools import lru_cache

rng = Random(82803)


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def union(xs):
    z = 0
    for x in xs:
        z |= x
    return z


def check():
    # Seven active cells, four overlapping groups, two optional pilots.
    vectors = {1 << i: rng.randrange(32) for i in range(10)}

    @lru_cache(None)
    def rank(x):
        basis = {}
        for i in bits(x):
            v = vectors[i]
            while v:
                p = v.bit_length()
                if p not in basis:
                    basis[p] = v
                    break
                v ^= basis[p]
        return len(basis)

    groups = [rng.randrange(128) for _ in range(4)]
    masks = [union(g for j,g in enumerate(groups) if s >> j & 1) for s in range(16)]
    pilots = [0, 128, 768, 896]
    cap = rng.randrange(1, 4)
    d = rng.randrange(4)
    allowed = [s for s in range(16) if s.bit_count() >= 4-d]
    full = masks[-1]

    @lru_cache(None)
    def values(x):
        return tuple(min(cap, rank(p | x)-rank(p)) for p in pilots)

    @lru_cache(None)
    def robust(x):
        return tuple(values(x & masks[s]) for s in allowed)

    def height(f):
        @lru_cache(None)
        def walk(x):
            return max((1+walk(x|i) for i in bits(full ^ x) if f(x|i) != f(x)), default=0)
        return walk(0)

    h = height(values)
    r = height(robust)
    assert h <= min(rank(full), cap*len(pilots))
    assert r*(d**d) <= ((d+1)**(d+1))*h
    count = 0
    for x in range(128):
        if x & ~full or robust(x) != robust(full):
            continue
        for s in allowed:
            for p in pilots:
                a, b = p | (x & masks[s]), p | masks[s]
                if rank(a)-rank(p) < cap:
                    assert rank(a) == rank(b)
                    for z in masks:
                        assert rank(a | z) == rank(b | z)
                    count += 1
    return count


if __name__ == '__main__':
    print(sum(check() for _ in range(500)), "below-cap reports passed")
