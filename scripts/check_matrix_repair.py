"""Binary off-block completion and two quotient filters. No numerical ranks."""
from random import Random
from check_diagonal_repair import solve, cut, dual, contract


def reduce_vector(basis, v):
    for i in sorted(basis, reverse=True):
        if v >> i & 1:
            v ^= basis[i]
    return v


def insert(basis, v):
    v = reduce_vector(basis, v)
    if v:
        basis[v.bit_length()-1] = v


def span(vectors):
    space = {}
    for v in vectors:
        insert(space, v)
    return space


def rank(cols, kernel=()):
    space = span(kernel)

    def r(S):
        return len(span(reduce_vector(space, cols[i]) for i in S))
    return r


def transpose(cols, r):
    return [sum(((v >> i) & 1) << j for j, v in enumerate(cols)) for i in range(r)]


def fill(cols, rows, keys, side):
    # Complete only side x side using columns from the other side.
    mask = sum(1 << i for i, x in enumerate(rows) if x in side)
    generators = [v & mask for v, x in zip(cols, keys) if x not in side]
    h = len(span(generators))
    result = [0]*len(cols)
    total = 0
    for x in side:
        keep = sum(1 << i for i, y in enumerate(rows) if y in side and y != x)
        basis = {}
        # Store full preimages of a basis of the projection off x.
        for v in generators:
            for j in sorted(basis, reverse=True):
                if v >> j & 1:
                    v ^= basis[j]
            if v & keep:
                basis[(v & keep).bit_length()-1] = v
        total += h-len(basis)
        for i, y in enumerate(keys):
            if y != x:
                continue
            v = cols[i] & keep
            for j in sorted(basis, reverse=True):
                if v >> j & 1:
                    v ^= basis[j]
            # The residual supported outside x supplies an extra generator.
            result[i] = (cols[i] & keep) ^ v ^ (v & keep)
    assert total <= h and len(span(result)) <= h+total
    return result


def check(rng, n):
    r = rng.randrange(1, n)
    E = set(range(n))
    order = rng.sample(range(n), n)
    a = [rng.randrange(1 << r) for _ in range(n-r)]
    ident = [1 << i for i in range(r)]
    full = rank(ident+a)
    k = rng.randrange(1, min(n, 7)+1)
    groups = [rng.randrange(k) for _ in E]
    rows, keys = groups[:r], groups[r:]
    cuts = [{i for i in E if bits >> groups[i] & 1} for bits in range(1 << k)]

    def direction(X):
        mask = sum(1 << i for i in X if i < r)
        return len(span(a[i-r] & mask for i in E-X if i >= r))

    X = max(cuts, key=direction)
    S = {groups[i] for i in X}
    T = set(groups)-S
    left = fill(a, rows, keys, S)
    right = transpose(fill(transpose(a, r), keys, rows, T), n-r)
    delta = [left[j] ^ right[j] ^ (v & sum(1 << i for i in range(r)
             if (i in X) != (j+r in X))) for j, v in enumerate(a)]
    c = [v ^ w for v, w in zip(a, delta)]
    assert all(not (v >> i & 1) or rows[i] == keys[j]
               for j, v in enumerate(c) for i in range(r))
    h = len(span(delta))
    assert h <= 5*max(cut(full, E, Y) for Y in cuts)
    H = solve(rank(ident+c), E, order)
    q = rank(ident+a, delta)
    z = rank(transpose(a, r)+[1 << i for i in range(n-r)], transpose(delta, r))
    tasks = [(dual(q, H), H, order[::-1]), (dual(z, E-H), E-H, order)]
    fixed = [set(), set()]
    for (task, pool, priority), settled in zip(tasks, fixed):
        assert task(pool) == h
        sample = {x for x in pool if rng.randrange(2)}
        opt = solve(task, sample, priority)
        cheaper = set()
        for x in priority:
            if x in pool and task(cheaper | {x}) == task(cheaper):
                settled.add(x)
            if x in opt:
                cheaper.add(x)
    for Y in cuts:
        assert sum(cut(task, pool, Y) for task, pool, _ in tasks) <= cut(full, E, Y)
    yes, no = fixed
    assert yes | solve(contract(full, yes), E-yes-no, order) == solve(full, E, order)
    return len(cuts), H != set(range(r))


if __name__ == '__main__':
    rng = Random(221)
    tests = [check(rng, rng.randrange(2, 19)) for _ in range(2000)]
    print(len(tests), "instances,", sum(n for n, _ in tests), "cuts,",
          sum(v for _, v in tests), "changed proxy bases")
