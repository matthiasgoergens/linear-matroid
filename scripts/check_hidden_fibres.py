"""Small binary checks for notes/lower-bounds/HIDDEN_FIBRES.md."""
from itertools import permutations
from math import comb
from random import Random


def greedy(cols, order):
    basis = {}
    chosen = set()
    for x in order:
        v = cols[x]
        while v:
            p = v.bit_length() - 1
            if p not in basis:
                basis[p] = v
                chosen.add(x)
                break
            v ^= basis[p]
    return chosen


def check(m, k, rng):
    n, Q, P = 2**m, 2**k, 2**(m-k)
    D = (m-1)//2
    mon = [a for a in range(n) if a.bit_count() <= D]
    # An invertible linear scrambling of coordinate cosets.
    labels = list(range(n))
    for _ in range(5*m):
        i, j = rng.sample(range(m), 2)
        labels = [x ^ (((x >> i) & 1) << j) for x in labels]
    cols = [sum(1 << j for j, a in enumerate(mon) if x & a == a)
            for x in labels]
    low = P - sum(comb(m-k, j) for j in range(D+1))
    orders = (permutations(range(Q)) if Q <= 4 else
              (rng.sample(range(Q), Q) for _ in range(6)))
    count = 0
    for pi in orders:
        freq = [0]*n
        for z in range(P):
            groups = [[i*P + (j ^ z) for j in range(P)] for i in pi]
            order = sum(groups, [])
            G = greedy(cols, order)
            assert len(G) == n//2
            for x in G:
                freq[x] += 1
            for A in groups:
                S = set(A)
                first = greedy(cols, A)
                last = greedy(cols, [x for x in order if x not in S]+A) & S
                assert len(last) == low and len(first) == P-low
                assert last <= G & S <= first
            count += 1
        for i in range(Q):
            row = freq[i*P:(i+1)*P]
            assert len(set(row)) == 1 and low <= row[0] <= P-low
    return count


if __name__ == "__main__":
    rng = Random(811)
    print(sum(check(m, k, rng) for m, k in [(3, 1), (5, 2), (7, 3), (9, 3)]),
          "orders checked")
