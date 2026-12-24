"""Check all shuffle cuts on small binary matroids and random Vámos shuffles."""
from itertools import permutations, combinations
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_rank_profile import profile


def check(rank, B, X, Y, rng=None):
    E = B | set(X)
    edges = profile(rank, set(), X, Y)
    shuffles = []
    for I in combinations(range(len(E)), len(X)):
        a, b = iter(X), iter(Y[::-1])
        order = [next(a) if i in I else next(b) for i in range(len(E))]
        shuffles.append((order, scan(rank, set(), order)))
    count = 0
    for _, H in shuffles if rng is None else rng.sample(shuffles, 3):
        S = B ^ H
        C = B & H
        V = H-B
        assert all((x in S) == (b in S) for x,b in edges)
        assert profile(rank, C, [x for x in X if x in S],
                       [b for b in Y if b in S]) == {(x,b) for x,b in edges if x in S}
        assert profile(rank, V, [x for x in X if x not in S],
                       [b for b in Y if b not in S]) == {(x,b) for x,b in edges if x not in S}
        for order, G in shuffles:
            left = scan(rank, C, [x for x in order if x in S])
            right = scan(rank, V, [x for x in order if x not in S])
            assert left == G & S and right == G-S
            if rng is not None:
                J = scan(rank, set(), rng.sample(sorted(E), len(E)))
                A = B ^ J
                prediction = scan(rank, B & J, [x for x in order if x in A])
                prediction |= scan(rank, J-B, [x for x in order if x not in A])
                assert len(prediction) == len(G)
                assert len(prediction ^ G) <= len(J ^ H) + len((J ^ H) - (H ^ G))
            count += 1
    return count


if __name__ == '__main__':
    count = 0
    for mask in range(64):
        cols = [1, 2, 4, mask & 7, mask >> 3]
        table = {frozenset(s): len(greedy(cols, (), s))
                 for i in range(6) for s in combinations(range(5), i)}
        for X in permutations((3,4)):
            for Y in permutations((0,1,2)):
                count += check(lambda a: table[frozenset(a)], {0,1,2}, X, Y)
    print(count, 'binary shuffle pairs')
    rng = Random(73)
    count = 0
    for _ in range(100):
        order = rng.sample(range(8),8)
        B = scan(vamos, set(), order)
        count += check(vamos, B, [x for x in order if x not in B],
                       [b for b in order if b in B], rng)
    print(count, 'Vamos shuffle pairs')
