"""Test globally maximal connected antichains on binary matroids."""
from itertools import combinations, product
from random import Random


def subsets(mask):
    original = mask
    while mask:
        yield mask
        mask = (mask-1) & original


def rank(columns, mask):
    basis = {}
    for i, x in enumerate(columns):
        if mask >> i & 1:
            while x and x.bit_length() in basis:
                x ^= basis[x.bit_length()]
            if x:
                basis[x.bit_length()] = x
    return len(basis)


def audit(columns, pred):
    n = len(columns)
    labels = [1 << i for i in range(n)]
    masks = range(1 << n)
    r = [rank(columns, S) for S in masks]
    available = {I: sum(x for x, p in zip(labels, pred) if not (x & I or p & ~I))
                 for I in masks if all(not (x & I and p & ~I) for x, p in zip(labels, pred))}
    connected = set()
    for I, F in available.items():
        for A in subsets(F):
            if A.bit_count() >= 2 and all(
                    r[I | X] + r[I | (A ^ X)] > r[I] + r[I | A]
                    for X in subsets(A) if X != A):
                connected.add(A)
    maximal = [A for A in connected if not any(not A & ~B and A != B for B in connected)]
    multiple = 0
    contraction = {}
    pairs = set()
    for A in maximal:
        ideals = [I for I, F in available.items() if not A & ~F]
        contraction[A] = ideals[0]
        multiple += len(ideals) > 1
        assert len({tuple(r[I | X]-r[I] for X in subsets(A)) for I in ideals}) == 1
        pairs.update(X for X in subsets(A) if X.bit_count() == 2)

    def exchange(I, x, y):
        return r[I] + 1 == r[I | x] == r[I | y] == r[I | x | y]

    witnesses = 0
    for S, F in available.items():
        for x, y in combinations([x for x in labels if x & F], 2):
            if exchange(S, x, y):
                witnesses += 1
                assert any(x & A and y & A and exchange(I | (S & A), x, y)
                           for A, I in contraction.items()), (columns, pred, S, x, y, contraction)

    def local(A, I, order):
        chosen = 0
        for x in order:
            if x & A:
                if r[I | x] > r[I]:
                    chosen |= x
                I |= x
        return chosen

    # Independently compute the exchange graph by testing adjacent swaps.
    def extensions(I, order, chosen):
        if not available[I]:
            yield order, chosen
        for x in labels:
            if x & available[I]:
                add = x if r[I | x] > r[I] else 0
                yield from extensions(I | x, order + (x,), chosen | add)

    answers = dict(extensions(0, (), 0))
    exchanges = set()
    decoded = {}
    for order, chosen in answers.items():
        vector = tuple(local(A, I, order) for A, I in contraction.items())
        assert decoded.setdefault(vector, chosen) == chosen, (columns, pred, order, vector)
        for A in maximal:
            assert chosen & next(x for x in order if x & A)
            assert not chosen & next(x for x in reversed(order) if x & A)
        for i in range(n-1):
            swap = order[:i] + (order[i+1], order[i]) + order[i+2:]
            if swap in answers and answers[swap] != chosen:
                exchanges.add(order[i] | order[i+1])
    assert exchanges == pairs
    return len(maximal), multiple, len(answers), len(exchanges), witnesses


if __name__ == '__main__':
    results = []
    # Every predecessor assignment in a fixed topological order, repeats allowed.
    for n in range(1, 4):
        for pred in product(*(range(1 << i) for i in range(n))):
            for columns in product(range(4), repeat=n):
                results.append(audit(columns, pred))
    rng = Random(711)
    for _ in range(600):
        n = rng.randrange(4, 8)
        dim = rng.randrange(1, n+1)
        columns = [rng.randrange(1 << dim) for _ in range(n)]
        p = rng.random() * 0.7
        pred = [sum(1 << j for j in range(i) if rng.random() < p) for i in range(n)]
        results.append(audit(columns, pred))
    maximal, multiple, orders, edges, witnesses = map(sum, zip(*results))
    assert multiple and edges
    print(f"{len(results)} cases, {maximal} maximal sets ({multiple} at several ideals), "
          f"{orders} extensions, {edges} exchange edges and {witnesses} witnesses passed.")
