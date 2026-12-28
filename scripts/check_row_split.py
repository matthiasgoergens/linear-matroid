"""Exhaust the small abstract cases and check the reverse padding."""
from itertools import combinations, permutations
from random import Random
from check_pair_tower import families, E, SUB
from check_batch_repair import scan
from row_split import projected, padded, direct_pairs, refine


def abstract():
    count = 0
    for bases in families():
        rank = {s: max(len(s & b) for b in bases) for s in SUB}.__getitem__
        for b in bases:
            for order in permutations(E-b):
                expect = set().union(*(scan(rank, b-set(j), order)
                                       for j in combinations(b, 2)))
                assert projected(rank, b, order) == expect
                count += 1
    return count


def nonsingular(mat, p):
    a = [row.copy() for row in mat]
    for i in range(len(a)):
        j = next(j for j in range(i, len(a)) if a[j][i] % p)
        a[i], a[j] = a[j], a[i]
        inv = pow(a[i][i], -1, p)
        for j in range(i+1, len(a)):
            t = a[j][i]*inv % p
            a[j] = [(x-t*y) % p for x, y in zip(a[j], a[i])]


def reverse():
    rng = Random(42)
    count = 0
    for p in (2, 5):
        for _ in range(500):
            cols = list(range(rng.randrange(1, 12)))
            rows = [{c: rng.randrange(p) for c in cols} for _ in range(rng.randrange(1, 12))]
            a, early, late = padded(rows, cols)
            nonsingular(a, p)
            rng.shuffle(cols)
            actual = direct_pairs(a, early+[len(early)+x for x in cols]+late, p)
            assert {x for x in cols if len(early)+x in actual} == refine(rows, cols)
            count += 1
    return count


def directions():
    for k in range(2, 7):
        r = 1 << k
        forms = list(range(1, r))
        data = list(range(r, 2*r))
        rows = [{x: (i & x).bit_count() % 2 for x in forms} |
                {x: int(x-r == i) for x in data} for i in range(r)]
        for d in forms:
            early = [x for x in forms if (x & d).bit_count() % 2 == 0]
            order = early+data+[x for x in forms if x not in early]
            assert refine(rows, order) & set(data) == {r+i for i in range(r) if i < (i ^ d)}


def solve_tests():
    from row_split import split_solver
    rng = Random(903)
    tests = 0
    for _ in range(3000):
        r, m = rng.randrange(0, 15), rng.randrange(0, 15)
        cols = list(range(m))
        alpha = rng.randrange(1, 8)
        rows = [[rng.randrange(alpha) for x in cols] for i in range(r)]
        order = rng.sample(cols, m)
        def least(batch):
            assert len(batch) <= r
            return [min(s, key=order.index) for s in batch]
        def greatest(s):
            return max(s, key=order.index)
        result, d, rounds = split_solver(rows, cols, least, greatest)
        assert result == refine(rows, order)
        assert rounds <= d and (r == 0 or (1 << d) <= r)
        tests += 1
    print(tests, 'refinement tests')


def mixed():
    from row_split import split_solver, ordered_tree
    rng = Random(704)
    for _ in range(3000):
        r, m = rng.randrange(1, 17), rng.randrange(0, 16)
        cols = list(range(m))
        cut = rng.randrange(m+1)
        alpha = rng.randrange(1, 6)
        rows = [[rng.randrange(2 if j < cut else alpha) for j in cols] for i in range(r)]
        if rng.randrange(2):
            rows[-1] = rows[0]
        order = rng.sample(cols, m)
        def least(batch):
            return [min(s, key=order.index) for s in batch]
        def greatest(s):
            return max(s, key=order.index)
        pivots = {}
        basis = []
        for j in order:
            if j >= cut:
                continue
            v = sum(row[j] << i for i, row in enumerate(rows))
            while v and v.bit_length() in pivots:
                v ^= pivots[v.bit_length()]
            if v:
                pivots[v.bit_length()] = v
                basis.append(j)
        result, d, rounds = split_solver(rows, cols[cut:], least, greatest, ordered_tree(rows, basis))
        assert result == refine(rows, order), (rows, order, basis, result)
        assert rounds <= d
    print('3000 mixed tables')


if __name__ == '__main__':
    print('abstract orders', abstract(), 'padded tables', reverse())
    directions()
    solve_tests()
    mixed()
