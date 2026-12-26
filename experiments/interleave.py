"""Check the exterior schedule and two-span descriptions in INTERLEAVE.md."""
from itertools import permutations, product
from random import Random


def basis(M, order):
    pivot, winners = {}, set()
    for i in order:
        x = M[i]
        while x and x.bit_length() in pivot:
            x ^= pivot[x.bit_length()]
        if x:
            pivot[x.bit_length()] = x
            winners.add(i)
    return winners


def dual(M):
    # M consists of the unit basis and then n bit rows.
    n = len(M)//2
    return [sum(((row >> j) & 1) << i for i, row in enumerate(M[n:]))
            for j in range(n)] + M[:n]


def spans(M, prefix, y):
    return y not in basis(M, prefix+(y,))


def seeds(A, B, u, X, Y):
    # B* / X is the dual of deleting X from B.
    N = dual(B)
    best = len(Y)
    for assignment in product(range(3), repeat=len(Y)):
        E, F, free = [tuple(y for y, a in zip(Y, assignment) if a == i)
                      for i in range(3)]
        if len(E)+len(F) >= best:
            continue
        if all(any(spans(A, X+E+u[:i], y) and spans(N, X+F+u[i:], y)
                   for i in range(len(u)+1)) for y in free):
            best = len(E)+len(F)
    return best


def test(A, B, u, X, Y):
    U, exterior = set(u), set(Y)
    g = basis(A, X+u) & U
    h = basis(B, Y+u) & U
    endpoint = best = len(Y)
    for perm in permutations(Y):
        for gaps in product(range(len(u)+1), repeat=len(Y)):
            if list(gaps) != sorted(gaps):
                continue
            seq = []
            for i in range(len(u)+1):
                seq.extend(y for y, j in zip(perm, gaps) if j == i)
                seq.extend(u[i:i+1])
            t = tuple(seq)
            cost = len(basis(A, X+t) & exterior) + len(exterior - basis(B, t))
            best = min(best, cost)
            if all(i in (0, len(u)) for i in gaps):
                endpoint = min(endpoint, cost)
            for full in (X+t, t+X, t[:2]+X+t[2:]):
                assert len(g-h) <= len(basis(A, full)-basis(B, full)) + cost
    assert best == seeds(A, B, u, X, Y)
    return len(g-h), endpoint, best


def random_matrix(rng):
    rows = [1, 2, 4, 8]
    for _ in range(20):
        i, j = rng.sample(range(4), 2)
        rows[i] ^= rows[j]
    return [1, 2, 4, 8] + rows


if __name__ == '__main__':
    # a,b,c,d and alpha,beta,e,f
    M = [1, 2, 4, 8, 1, 14, 5, 9]
    X, Y = (2, 3), (6, 7)
    assert test(M, M, (0, 4, 1, 5), X, Y) == (0, 1, 0)
    assert test(M, M, (0, 4, 1, 5), Y, X) == (0, 1, 0)
    M = [1, 2, 4, 8, 8, 9, 7, 13]
    assert test(M, M, (1, 4, 0, 5), X, Y) == (0, 1, 1)
    rng = Random(37)
    count = 0
    for _ in range(20):
        A, B = random_matrix(rng), random_matrix(rng)
        for order in permutations((0, 1, 4, 5)):
            test(A, B, order, X, Y)
            test(B, A, order, Y, X)
            count += 2
    print(count, 'ordered tests plus two fixed examples passed')
