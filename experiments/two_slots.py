"""Test the order criterion of TWO_SLOTS.md, including both orientations."""
from itertools import permutations
from random import Random

from interval_factor import inverse, indices


def components(n, edges):
    c = list(range(2*n))
    for x, y in edges:
        old, new = c[x], c[y]
        c = [new if v == old else v for v in c]
    return c


def transpose(edges):
    return {(y, x) for x, y in edges}


def allowed_pairs(n, A, B, p, q):
    assert all(p.index(x) < p.index(y) for x, y in A)
    assert all(q.index(y) < q.index(x) for x, y in B)
    row = components(n, [(x, y) for x, y in A if q.index(y) < q.index(x)])
    col = components(n, [(x, y) for x, y in B if p.index(x) < p.index(y)])
    return {(x, y) for x in range(n) for y in range(n, 2*n)
            if p.index(x) < p.index(y) and q.index(y) < q.index(x)
            and row[x] == row[y] and col[x] == col[y]}


def slots(order, Y, A, B, sampled):
    n = len(order)
    pos = {x: i for i, x in enumerate(order)}
    lo, hi = dict.fromkeys(Y, n), dict.fromkeys(Y, -1)
    for x, y in A:
        hi[y] = max(hi[y], pos[x])
    for x, y in B:
        lo[y] = min(lo[y], pos[x])
    row = components(n, ((x, y) for x, y in A if lo[y] <= pos[x]))
    col = components(n, ((x, y) for x, y in B if y in sampled and pos[x] <= hi[y]))
    return {(x, y) for x in order for y in sampled
            if lo[y] <= pos[x] <= hi[y] and row[x] == row[y] and col[x] == col[y]}


def check(a, p, q, b=None):
    n = len(a)
    X, Y = set(range(n)), set(range(n, 2*n))
    A = {(x, n+i) for i in X for x in indices(a[i])}
    B = {(i, n+j) for i, v in enumerate(inverse(a) if b is None else b) for j in indices(v)}
    allowed = allowed_pairs(n, A, B, p, q)
    directions = [(X, Y, A, B, allowed), (Y, X, transpose(B), transpose(A), transpose(allowed))]

    def works(direction, D=None, S=None):
        left, right, first, second, good = direction
        def test(order):
            predicted = slots(order, right, first, second, right if S is None else S)
            if S is None:
                return predicted <= good
            return all(x not in D for x, _ in predicted)
        for baseline in [p, q]:
            if test(sorted(left, key=baseline.index)):
                return True
        return any(test(order) for order in permutations(sorted(left)))

    if any(works(t) for t in directions):
        return 'single'
    # For fixed D it suffices to test the largest S, since shrinking S
    # can only remove edges in either test.
    for mask in range(1, 1 << n):
        D = set(indices(mask))
        S = Y - {y for x, y in allowed if x in D}
        if not S:
            continue
        if not works(directions[0], D, S) and not works(directions[1], S, D):
            return 'unresolved'
    return 'adaptive'


def random_case(n, rng, separate):
    a = [1 << i for i in range(n)]
    for _ in range(3*n):
        i, j = rng.sample(range(n), 2)
        a[i] ^= a[j]

    def extension(supports, first, second):
        order = []
        while len(order) < 2*n:
            ready = [i for i in range(2*n) if i not in order and
                     (i//n == first or all(first*n+j in order
                                            for j in indices(supports[i-second*n])))]
            order.append(rng.choice(ready))
        return order
    b = [rng.randrange(1 << n) for _ in range(n)] if separate else inverse(a)
    return a, extension(a, 0, 1), extension(b, 1, 0), b


def obstruction():
    rows = [67, 105, 66, 148, 140, 40, 95, 156]
    a = [v & 31 for v in rows[:5]]
    b = [v & 31 for v in inverse(rows)[:5]]
    p = [3, 2, 9, 4, 8, 0, 6, 1, 7, 5]
    q = [6, 5, 1, 7, 0, 8, 3, 9, 4, 2]
    X, Y = set(range(5)), set(range(5, 10))
    A = {(x, 5+i) for i, v in enumerate(a) for x in indices(v)}
    B = {(i, 5+j) for i, v in enumerate(b) for j in indices(v)}
    D, S = X - {2}, Y - {5}
    good = allowed_pairs(5, A, B, p, q)
    assert good == {(0, 5), (1, 5), (3, 5), (2, 8), (2, 9)}
    for start in X | Y:
        reached = {start}
        for _ in range(9):
            reached |= {v for u, v in A | transpose(B) if u in reached}
        assert reached == X | Y
    for order in permutations(sorted(X)):
        bad = (0, 7) if order.index(0) < order.index(1) else (1, 6)
        assert bad in slots(order, Y, A, B, S)
    for order in permutations(sorted(Y)):
        bad = (8, 4) if order.index(8) < order.index(9) else (9, 3)
        assert bad in slots(order, X, transpose(B), transpose(A), D)
    assert check(a, p, q, b) == 'unresolved'


if __name__ == '__main__':
    obstruction()
    assert check([12, 26, 9, 21, 2], [3, 2, 1, 5, 4, 6, 9, 0, 7, 8],
                 [5, 9, 8, 1, 7, 4, 6, 2, 3, 0]) == 'adaptive'
    for separate in (False, True):
        rng = Random(19)
        for n in range(3 if separate else 4, 7):
            stats = {'single': 0, 'adaptive': 0, 'unresolved': 0}
            for _ in range(2000):
                stats[check(*random_case(n, rng, separate))] += 1
            print('separate' if separate else 'same', n, stats)
