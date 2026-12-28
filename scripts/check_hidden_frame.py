"""Exercise both completions of the hidden-quotient algorithm."""
from itertools import permutations
from random import Random
from check_circuit_birth import binary
from check_batch_repair import scan, vamos
from hidden_frame import discover, solve, via_forests

rng = Random(998)
counts = [0]*5


def check(rank, B, order, d, promised=True):
    key = {e:i for i,e in enumerate(order)}
    def less(i,j):
        return key[i] < key[j]
    X = set(order)-B
    data = discover(rank, B, X, d, less)
    got = solve(rank, B, X, d, less, rng)
    counts[0] += 1
    if data is None:
        assert not promised and got is None
        counts[1] += 1
        return
    A,U,named = data
    counts[2] += bool(A)
    counts[3] += bool(U)
    fixed = A | U
    def minor(s):
        return rank(s | fixed)-rank(fixed)
    C = B-U
    counts[4] += minor(C) < len(C)
    for x,t in named.items():
        p = {b for b in C if less(b,x)} | t
        assert len(t) <= 2 and minor(p | {x}) == minor(p)
    second = via_forests(minor, C, named, less, rng)
    assert second == scan(rank, fixed, [x for x in order if x not in fixed])
    assert got == scan(rank, set(), order)


def main():
    # Try the nonrepresentable example without a quotient promise.
    B = {0,1,2,4}
    for _ in range(80):
        order = rng.sample(range(8),8)
        check(vamos,B,order,1,False)
    for m in range(1,4):
        B = set(range(m))
        cols = [1 << i for i in B] + [2**m-1]*m
        for order in permutations(range(2*m)):
            check(binary(cols), B, order, 1)
    # A hidden quotient kills the noise directions. Arbitrary cheap
    # coordinates are allowed even when the original columns are dense.
    for _ in range(260):
        m = rng.randrange(4,26)
        d = rng.randrange(4)
        B = set(range(m))
        n = rng.randrange(m+1, 2*m+6)
        order = rng.sample(range(n),n)
        cols = [1 << i for i in range(m)]
        noise = [rng.getrandbits(m) for _ in range(d)]
        for x in range(m,n):
            t = set(rng.sample(range(m),2))
            v = sum(1 << i for i in B if i in t or
                    (order.index(i)<order.index(x) and rng.randrange(2)))
            for z in noise:
                if rng.randrange(2):
                    v ^= z
            cols.append(v)
        check(binary(cols), B, order, d)
    for m in (7,14,28):
        B = set(range(m))
        # All outsiders first. One heavy column establishes an anchor.
        cols = [1 << i for i in B] + [2**m-1] + [
            (2**m-1) ^ (1 << i) ^ (1 << ((i+1)%m)) for i in B]
        check(binary(cols), B, list(range(m,len(cols)))+list(B), 1)
        check(binary(cols), B, list(range(m,len(cols)))+list(B), 0,False)
    print('total, rejected, used anchors, trimmed, dependent:',counts)


if __name__ == '__main__':
    main()
