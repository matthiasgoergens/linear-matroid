"""Audit span interpolation and the minimum-anchor duel."""
from itertools import permutations, product
from math import comb
from random import Random

from check_probe_pool import bits, check, larger


def slots(X, m, u, v, before, limits=None):
    cuts = {0: 0, m+1: X}
    cost = 0

    def visit(l, r, a, b):
        nonlocal cost
        if r == l+1:
            return
        if limits:
            assert comb(a+b, a) >= r-l and min(a, b) > 0
            i = l+min(r-l-1, comb(a+b-1, a-1))
        else:
            i = (l+r)//2
        L, R = cuts[l], X ^ cuts[r]
        base = cost-u[L]-v[R]
        for x in bits(X ^ (L | R)):
            if u[L | x] == u[L]:
                L |= x
            elif v[R | x] == v[R]:
                R |= x
            else:
                cost += 1
                if before(i, x):
                    L |= x
                else:
                    R |= x
        assert cost == base+u[L]+v[R] and L == X ^ R
        cuts[i] = L
        visit(l, i, a-1, b)
        visit(i, r, a, b-1)

    a, b = limits or (m.bit_length(),)*2
    visit(0, m+1, a, b)
    assert cost <= a*u[X]+b*v[X]
    return cuts


rng = Random(707)


def audit(m, low, high, stats, d=3):
    X = (1 << d)-1
    E = (1 << (d+m))-1
    dual = [s.bit_count()+high[E-s]-d for s in range(E+1)]
    anchors = list(bits(E-X))
    orders = permutations(anchors) if d == 3 else [rng.sample(anchors, m)]
    for order in orders:
        gaps = (product(range(m+1), repeat=d) if d == 3 else
                [rng.choices(range(m+1), k=d) for _ in range(12)])
        for gap in gaps:
            real = [sum(1 << j for j, g in enumerate(gap) if g < i)
                    for i in range(m+2)]
            limits = rng.choice([None, (1, m), (m, 1), (2, 2)])
            cuts = slots(X, m, low, dual, lambda i, x: real[i] & x, limits)
            prefix = 0
            losses = [0, 0]
            for i, y in enumerate(order, 1):
                S, T = cuts[i], real[i]
                assert not cuts[i-1] & ~S
                for j, (rank, C, D, P) in enumerate([
                        (low, S, T, prefix),
                        (dual, X ^ S, X ^ T, (E-X) ^ prefix ^ y)]):
                    assert rank[C | D] == rank[D]
                    if rank[P | C | y] == rank[P | C]:
                        assert rank[P | D | y] == rank[P | D]
                        losses[j] += 1
                prefix |= y
            assert sum(losses) >= m
            stats['orders'] += 1


if __name__ == '__main__':
    check(audit)
    larger(audit)
