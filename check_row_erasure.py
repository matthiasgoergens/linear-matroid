"""All complete binary flags through rank four, with every linear quotient."""
from functools import lru_cache

ZERO = frozenset([0])


def add(space, x):
    return space | frozenset(v ^ x for v in space)


@lru_cache(None)
def plus(a, b):
    return frozenset(v ^ w for v in a for w in b)


def flags(r, p=ZERO):
    if len(p) == 1 << r:
        yield (p,)
    else:
        for q in {add(p, x) for x in range(1 << r) if x not in p}:
            for tail in flags(r, q):
                yield (p,) + tail


@lru_cache(None)
def circuits(p):
    # A dependence of the coordinate rows modulo p is a vector in p.
    return tuple(sorted(x for x in p if x and
                        not any(y and y != x and y & x == y for y in p)))


def good(flag, ker, d):
    return all(c.bit_count() <= d for p in flag for c in circuits(plus(p, ker)))


def coordinates(mask):
    return frozenset(x for x in range(mask + 1) if x & mask == x)


def scan(flag, d):
    mask = 0
    for p in flag:
        while True:
            bad = [c for c in circuits(plus(p, coordinates(mask))) if c.bit_count() > d]
            if not bad:
                break
            c = bad[0]
            assert not c & mask
            mask |= c & (c - 1)
    assert good(flag, coordinates(mask), d)
    return mask.bit_count()


def check(r):
    orders = list(flags(r))
    kernels = {p for flag in orders for p in flag}
    for flag in orders:
        for d in range(1, r + 1):
            feasible = [z for z in kernels if good(flag, z, d)]
            h = min(len(z).bit_length() - 1 for z in feasible)
            k = min(m.bit_count() for m in range(1 << r) if good(flag, coordinates(m), d))
            assert h <= k <= d * h
            for z in feasible:
                support = 0
                for v in z:
                    support |= v
                assert support.bit_count() <= d * (len(z).bit_length() - 1)
                assert good(flag, coordinates(support), d)
            assert k <= scan(flag, d) <= (2 * d - 1) * h
    print(r, len(orders), 'flags,', len(kernels), 'kernels')


def sharp(d):
    r = 2 * d
    p = ZERO
    flag = [p]
    for x in [(1 << r) - 1] + [1 << j for j in range(r)]:
        p = add(p, x)
        flag.append(p)
    assert not good(flag, ZERO, d)
    assert good(flag, add(ZERO, (1 << d) - 1), d)
    assert scan(flag, d) == 2*d - 1
    assert min(m.bit_count() for m in range(1 << r)
               if good(flag, coordinates(m), d)) == d


if __name__ == '__main__':
    for rank in range(1, 5):
        check(rank)
    for width in range(1, 5):
        sharp(width)
    print('sharp examples passed')
