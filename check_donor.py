"""Enumerate the donor erasure experiment with exact rational probabilities."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from check_batch_repair import scan, vamos
from check_circuit_birth import binary


def check(rank, rng, k):
    labels = list(range(8))
    n = rng.randrange(2, 5)
    blocks = [set(labels[i::n]) for i in range(n)]
    def row():
        return scan(rank, set(), rng.sample(labels, 8))
    rows = [row(), row()]
    y = [rng.randrange(-4, 5) for _ in labels]
    a = [rng.randrange(1, 5) for _ in labels]

    def score(z):
        w = [y[i] + 2*a[i]*(i in z) for i in labels]
        basis = scan(rank, set(), sorted(labels, key=w.__getitem__, reverse=True))
        return sum(w[i] for i in basis)

    # Ternary states 0, 1, 2 denote empty, first row and second row.
    values = {z: score(set().union(*(blocks[i] & rows[x-1]
                                    for i,x in enumerate(z) if x)))
              for z in product(range(3), repeat=n)}
    zero = values[(0,)*n]
    W = sum(Q(values[tuple(x if j == i else 0 for j in range(n))]-zero, 2)
            for x in (1, 2) for i in range(n))
    f, d = {}, {}
    for i in range(n+1):
        for j in range(n-i+1):
            total = loss = count = 0
            for fresh in combinations(range(n), i):
                for shared in combinations(sorted(set(range(n))-set(fresh)), j):
                    for table in product((1, 2), repeat=k):
                        for draws in product((1, 2), repeat=i):
                            z = [0]*n
                            for pos, x in zip(fresh, draws):
                                z[pos] = x
                            for donors in product(range(k), repeat=j):
                                for pos, r in zip(shared, donors):
                                    z[pos] = table[r]
                                v = values[tuple(z)]
                                for pos, r in zip(shared, donors):
                                    if r == 0:
                                        z[pos] = 0
                                total += v
                                loss += v-values[tuple(z)]
                                count += 1
            f[i,j], d[i,j] = Q(total,count), Q(loss,count)
            assert 0 <= d[i,j] <= j*W/(n*k)
    for i in range(n):
        for j in range(n-i):
            assert f[i,j+1]-f[i+1,j] <= d[i,j]-d[i+1,j]
    gap = f[0,n]-f[n,0]
    for h in range(1, n+1):
        assert gap <= W*(Q(n-1,2*k*h)+Q(h-1,2*n))
    return gap


if __name__ == '__main__':
    rng = Random(886)
    gaps = [check(vamos if i%2 else binary([rng.randrange(16) for _ in range(8)]),
                  rng, 2+i//2%2) for i in range(100)]
    print(len(gaps), 'tables of expectations, signed gaps from', min(gaps), 'to', max(gaps))
