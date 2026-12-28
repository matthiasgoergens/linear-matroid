"""Parallel affine recovery. A batch is frozen before any answers arrive."""
from itertools import product
from random import Random
from check_affine_order import sample, transform
from check_boundary import greedy


def extend(base, pool, dim):
    basis = list(base)
    span = {0}
    for x in basis:
        assert x not in span
        span |= {x ^ y for y in span}
    for x in pool:
        if len(basis) == dim:
            break
        if x not in span:
            basis.append(x)
            span |= {x ^ y for y in span}
    assert len(basis) == dim
    return basis, span


def sweep(space, directions):
    # For each direction omit one basis vector in its expansion.
    coords = {0: 0}
    for i, x in enumerate(space):
        coords.update({y ^ x: v | (1 << i) for y, v in coords.items()})
    tests = {}
    for v in directions:
        skip = (coords[v] & -coords[v]).bit_length() - 1
        tests[v] = [(x, x ^ v) for x in [0] + space if x != space[skip]]
    return tests


def decode(space, v, replies):
    values = {x: int(not ans) for (x, _), ans in replies}
    for x in space:
        if x not in values:
            # Evaluate at x^v using only transmitted anchors.
            _, span = extend([], [z for z in space if z != x], len(space)-1)
            assert x ^ v in span
            break
    table = {0: values[0]}
    for x in space:
        if x in values:
            table.update({y ^ x: z ^ values[x] ^ values[0] for y, z in table.items()})
    table.update({y ^ v: z ^ 1 for y, z in table.items()})
    return table


def recover(m, rounds, batch):
    points = range(1 << m)
    standard = [1 << i for i in range(m)]
    sizes = [m//rounds + int(i < m % rounds) for i in range(rounds)] + [0]
    complete, pending, V = [], [], []
    cost = 0
    for i, k in enumerate(sizes[:-1]):
        kernel = [x for x in points if all(row[x] == row[0] for row in complete)]
        if i == 0:
            V = standard[:k]
        _, vs = extend(V, [], k)
        last = i+1 == rounds
        width = len(pending) + k + sizes[i+1]
        W = standard if last else extend(V, kernel, width)[0]
        assert len(W) == (m if last else width)
        queries = sweep(standard, pending)
        fresh = sweep(W, sorted(vs - {0}))
        assert not queries.keys() & fresh.keys()
        queries.update(fresh)
        flat = [p for pairs in queries.values() for p in pairs]
        cost += len(flat)
        ans = iter(batch(flat))
        replies = {v: [(p, next(ans)) for p in pairs] for v, pairs in queries.items()}
        complete.extend(decode(standard, v, replies[v]) for v in pending)
        distinct = {}
        for v in fresh:
            f = decode(W, v, replies[v])
            distinct[tuple(f[x] for x in [0]+W)] = (v, f)
        assert len(distinct) == k
        if last:
            complete.extend(f for v, f in distinct.values())
        else:
            pending = [v for v, f in distinct.values()]
            partial = [f for v, f in distinct.values()]
            pool = [x for x in partial[0] if all(f[x] == f[0] for f in complete + partial)]
            V, _ = extend([], pool, sizes[i+1])
    assert len(complete) == m
    assert cost <= m*m + 4*m*(2**max(sizes)-1)
    if rounds == 1:
        assert cost == m*(2**m-1)
    return {x for x in points if 2*sum(row[x] for row in complete) < m}


def check(m, a):
    expected = {x for x, y in enumerate(a) if 2*y.bit_count() < m}
    for r in range(1, m+1):
        assert recover(m, r, lambda pairs: [a[x] < a[y] for x, y in pairs]) == expected


if __name__ == '__main__':
    for cols in product(range(8), repeat=3):
        if len(greedy(list(cols), (), range(3))) == 3:
            for b in range(8):
                check(3, transform(3, cols, b))
    rng = Random(308)
    for m in [1, 5, 7, 9]:
        for _ in range(12):
            check(m, sample(m, rng))
    print("All round budgets passed on 1344 affine maps at m=3 and 48 sampled maps")
