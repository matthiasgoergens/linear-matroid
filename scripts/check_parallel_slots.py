"""Compare independent batched pivots with the real order and exact sample laws."""
from collections import Counter
from itertools import product
from random import Random

from check_probe_pool import bits, check, larger

rng = Random(411)


def pivot(A, B, X, u, v, ask, divisor):
    L, R = A, X ^ B
    while True:
        pending = []
        for x in bits(X ^ (L | R)):
            if u[L | x] == u[L]:
                L |= x
            elif v[R | x] == v[R]:
                R |= x
            elif rng.randrange(divisor) == 0:
                pending.append(x)
        replies = [ask(x) for x in pending]
        for x, early in zip(pending, replies):
            if early:
                L |= x
            else:
                R |= x
        if divisor == 1:
            assert L == X ^ R
            return L
        divisor //= 2


def audit(m, low, high, stats, d=3):
    X = (1 << d)-1
    E = (1 << (d+m))-1
    v = [s.bit_count()+high[E-s]-d for s in range(E+1)]
    for gap in product(range(m+1), repeat=d) if d == 3 else [
            rng.choices(range(m+1), k=d) for _ in range(16)]:
        real = [sum(1 << j for j, g in enumerate(gap) if g < i)
                for i in range(m+2)]
        cuts = {0: 0, m+1: X}

        def visit(l, r):
            if r-l == 1:
                return
            pivots = sorted(rng.sample(range(l+1, r), min(3, r-l-1)))
            prev = l
            for i in pivots:
                C = pivot(cuts[l], cuts[r], X, low, v, lambda x: x & real[i], 4)
                cuts[i] = cuts[prev] | C
                stats['uncrossed'] += cuts[i] != C
                visit(prev, i)
                prev = i
            visit(prev, r)

        visit(0, m+1)
        for i in range(1, m+1):
            C, T = cuts[i], real[i]
            assert not cuts[i-1] & ~C
            assert low[C | T] == low[T]
            assert v[X ^ (C & T)] == v[X ^ T]
        stats['orders'] += 1


def exact_law():
    # Independent partition matroids with different parallel classes.
    X = 255
    u = [sum(bool(s & a) for a in (3, 12, 48, 192)) for s in range(X+1)]
    v = [sum(bool(s & a) for a in (85, 170)) for s in range(X+1)]
    stats = Counter()
    for T in range(X+1):
        for q in (0, 1, 3, 7):
            remaining = gained = 0
            for S in range(X+1):
                L, R = S & T, S & ~T
                weight = q**(X ^ S).bit_count()
                remaining += weight*sum(u[L | x] > u[L] and v[R | x] > v[R]
                                        for x in bits(X ^ S))
                gained += weight*(u[L]+v[R])
                stats['samples'] += 1
            assert remaining <= q*gained
            stats['laws'] += 1
    print(stats)


if __name__ == '__main__':
    exact_law()
    check(audit)
    larger(audit)
