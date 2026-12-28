"""Verify the two bases and every translated greedy pair over GF(3)."""
from itertools import product


def rank(cols):
    basis = {}
    for col in cols:
        v = list(col)
        for i in range(len(v)):
            x = v[i]
            if not x:
                continue
            if i not in basis:
                basis[i] = [(x * z) % 3 for z in v]
                break
            v = [(z - x * b) % 3 for z, b in zip(v, basis[i])]
    return len(basis)


def check(k):
    r = 1 << k
    unit = [[int(i == j) for j in range(2*r)] for i in range(2*r)]
    def sign(s, i):
        return (-1) ** ((s & i).bit_count() % 2)
    def selector(s, b):
        u = [sign(s, i) for i in range(r)]
        return u + [b*x for x in u]
    assert rank(unit) == rank([selector(s, b) for s in range(r) for b in (-1, 1)]) == 2*r
    for d in range(r):
        front = [selector(s, sign(s, d)) for s in range(r)]
        assert rank(front) == r
        assert rank(front + unit[:r]) == 2*r
        for i in range(r):
            assert rank(front + [unit[i], unit[r+(i ^ d)]]) == r+1
        if k <= 3:
            for flips in product(range(2), repeat=r):
                winners = [unit[r+(i ^ d) if b else i] for i, b in enumerate(flips)]
                assert rank(front + winners) == 2*r
    print(r, 'shifts verified on', 4*r, 'labels')


if __name__ == '__main__':
    for k in range(1, 5):
        check(k)
