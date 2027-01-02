"""Exact product-sample bills on small binary matroids and lifted pairs."""
from itertools import product
from fractions import Fraction as F


def ranks(cols):
    rows = [0]
    spans = [1]  # bitset of vectors in the span
    for v in cols:
        for i in range(len(rows)):
            b = spans[i]
            rows.append(rows[i] + (1 - ((b >> v) & 1)))
            spans.append(b | sum(1 << (x ^ v) for x in range(8) if b >> x & 1))
    return rows


def check(r):
    n = len(r).bit_length()-1
    bills = [[0,0,0] for _ in range(n+1)]
    for s in range(1 << n):
        size = s.bit_count()
        paid = rejected = 0
        for i in range(n):
            bit = 1 << i
            paid += bool(s & bit) and r[s ^ bit] == r[s]
            cheaper = s & (bit-1)
            rejected += r[cheaper | bit] == r[cheaper]
        for i,c in enumerate((size-r[s],paid,rejected)):
            bills[size][i] += c
    prev = n-r[-1]
    gains = []
    for j in range(2,17):
        v,c,d = (F(sum(row[i]*(j-1)**(n-k) for k,row in enumerate(bills)), j**n)
                 for i in range(3))
        assert d == j*v
        assert c <= (j-1)*(prev-v)
        assert 2*v <= prev+max(0,d-c)
        gains.append(d-c)
        prev = v
    if all(s.bit_count() <= 2*r[s] for s in range(1 << n)):
        assert gains[0] <= 0
    return gains


if __name__ == "__main__":
    for a in product(range(8),repeat=4):
        check(ranks((1,2,4)+a))
    print("4096 binary presentations, all 15 rates")
    for h in (0,1,2):
        rank = [min(6,s.bit_count(),((s | (s >> 6)) & 63).bit_count()+h)
                for s in range(4096)]
        gains = check(rank)
        print("six pairs, lift", h, "half gain", gains[0], "quarter gain", gains[2])
