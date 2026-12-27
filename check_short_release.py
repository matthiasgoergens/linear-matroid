"""Check local amplification and the short-versus-long binary example."""
from fractions import Fraction as Q
from itertools import product, permutations
from random import Random


def span(cols):
    s = {0}
    for v in cols:
        s |= {x ^ v for x in s}
    return s


def subsets(s):
    return [frozenset(i for i, b in zip(s, flags) if b)
            for flags in product(range(2), repeat=len(s))]


def check(cols, order, r):
    B = frozenset(range(r))
    masks = subsets(B)
    F = {}
    for T in masks:
        space = span(cols[i] for i in B-T)
        free = set()
        for i in order:
            if cols[i] not in space:
                free.add(i)
                space |= {x ^ cols[i] for x in space}
        F[T] = free
    H = {s: set.union(F[s], *(F[s | {i}] for i in B)) for s in masks}
    p = Q(1, 4)
    mass = {s: p**len(s)*(1-p)**(r-len(s)) for s in masks}
    w = sum(mass[s]*len(H[s]) for s in masks)
    for X in masks:
        sizes = []
        for y in F[X]:
            pre = [cols[i] for i in order[:order.index(y)]] + [cols[i] for i in B-X]
            d = min(len(t) for t in masks if t <= X and
                    cols[y] in span(pre + [cols[i] for i in t]))
            sizes.append(d)
            mu = sum(mass[s] for s in masks if y in F[s & X])
            h = sum(mass[s] for s in masks if y in H[s])
            assert mu <= p*d*h
        for d in range(1, r+1):
            assert p*len(X) <= p*d*w + sum(a > d for a in sizes)


def chain(m):
    u = [1 << i for i in range(m+1)]
    v = [1 << (m+i+1) for i in range(m)]
    prefix = []
    for i in range(1, m+1):
        short = [u[i-1], v[i-1], u[i]]
        long = [u[0], *v[:i], u[i]]
        x = u[0] ^ u[i]
        for b in v[:i]:
            x ^= b
        assert x in span(prefix + short)
        assert x in span(prefix + long)
        assert all(x not in span(prefix + [z for z in long if z != a]) for a in long)
        prefix.append(x)
    assert len(span(prefix + [u[0]] + v)) == 2**(2*m+1)


if __name__ == '__main__':
    for a in product(range(4), repeat=2):
        for perm in permutations(range(4)):
            check([1, 2, *a], perm, 2)
    rng = Random(56)
    for _ in range(100):
        check([1, 2, 4, 8] + rng.sample(range(16), 4), rng.sample(range(8), 8), 4)
    for m in range(1, 9):
        chain(m)
    print("384 exhaustive rank-two and 100 random rank-four cases, 8 binary chains passed")
