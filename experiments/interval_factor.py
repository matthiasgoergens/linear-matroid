"""Check both full binary bases in INTERVAL_FACTOR.md using bit rows."""
from itertools import chain


def inverse(rows):
    n = len(rows)
    a = [v | (1 << (n+i)) for i, v in enumerate(rows)]
    for i in range(n):
        pivot = next(j for j in range(i, n) if (a[j] >> i) & 1)
        a[i], a[pivot] = a[pivot], a[i]
        for j in range(n):
            if i != j and (a[j] >> i) & 1:
                a[j] ^= a[i]
    return [v >> n for v in a]


def indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length()-1
        bits ^= bit


def design(h):
    # P is given by pair order. Q events are (is_b, index).
    if h == 0:
        return [1], [1], [0], [(False, 0), (True, 0)]
    e, f, p, q = design(h-1)
    n, a = len(e), 1 << (h-1)
    axes = [1 << i for i in range(a)]
    mid = range(2*n, 2*n+a)
    return (e + [x << a for x in e] + [x | (x << a) for x in axes],
            f + [x | (x << a) for x in f] + [x << a for x in axes],
            [n+i for i in p] + list(mid) + p,
            [(False, i) for i in mid] + q + [(b, n+i) for b, i in q]
            + [(True, i) for i in mid])


def check(h):
    e, f, p, q = design(h)
    n, k = len(e), 1 << h
    assert 2*n == (h+2)*k
    qr = {x: i for i, x in enumerate(q)}
    pr = {x: i for i, x in enumerate(p)}
    d = [0]*n
    for i, row in enumerate(e):
        for j, col in enumerate(f):
            if (row & col).bit_count() % 2 == 0:
                assert i != j
            elif i != j and qr[True, i] > qr[False, j]:
                assert pr[i] < pr[j] and qr[False, i] < qr[True, j]
                d[i] |= 1 << j
    # Coordinates of G in H. The extra H labels are first in Q.
    lower = [sum(1 << j for j, v in enumerate(f) if v & (1 << i))
             for i in range(k)]
    matrix = list(chain((x | (r << n) for x, r in zip(d, e)),
                        (x | (1 << (n+i)) for i, x in enumerate(lower))))
    inv = inverse(matrix)
    assert inverse(inv) == matrix
    missing = 0
    for i in range(n):
        assert all(pr[i] < pr[j] and qr[False, i] < qr[True, j]
                   for j in indices(matrix[i] & ((1 << n)-1)))
        assert inv[i] & (1 << i)
        for j in indices(inv[i] & ((1 << n)-1)):
            if j != i:
                assert qr[True, i] < qr[False, j]
                missing += int(pr[i] > pr[j])
    assert h == 0 or missing > 0
    print(f"h={h} rank_budget={k} broken={n} G_order_violations={missing}")


if __name__ == "__main__":
    for height in range(8):
        check(height)
