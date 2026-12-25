"""Endpoint stability of private fallback leaves and their composition."""
from itertools import product, permutations
from random import Random
from check_repeat_rows import canonical
from check_transversal_nomination import greedy


def solve(r, c, adj, order, tape, path=(), prune=True):
    if not r or not c:
        return set()
    if path not in tape:
        items = [x for x in order if x in r or x in c]
        columns = [1 << x if x in r else adj[x] for x in items]
        mask = sum(1 << i for i in r)
        f = greedy(columns, mask)
        assigned = canonical(columns, mask, f)
        assert len(assigned) == len(r)
        return {(i, items[j]) for i, j in assigned.items() if items[j] in c}
    side = len(path) % 2
    args = [r, c]
    args[side] = args[side] & tape[path]
    a = solve(*args, adj, order, tape, path+(0,), prune)
    rem = [r - {i for i, _ in a}, c - {j for _, j in a}]
    rem[side] -= tape[path]
    if prune:
        rem[side] = {e[side] for e in product(*rem)
                     if adj[e[1]] >> e[0] & 1 and order.index(e[1]) < order.index(e[0])}
    return a | solve(*rem, adj, order, tape, path+(1,), prune)


def check(r, c, adj, order, tape):
    def ends(a):
        return {i for e in a for i in e}
    active = {(i, j) for i, j in product(r, c)
              if adj[j] >> i & 1 and order.index(j) < order.index(i)}
    a = solve(r, c, adj, order, tape)
    used = ends(a)
    assert a <= active and len(used) == 2*len(a)
    assert all(i in used or j in used for i, j in active)
    assert used == ends(solve(r, c, adj, order, tape, prune=False))
    for x in (r | c) - used:
        assert used == ends(solve(r-{x}, c-{x}, adj, order, tape))


if __name__ == '__main__':
    for a, b in product(range(4), repeat=2):
        for order in permutations(range(4)):
            check({0, 1}, {2, 3}, {2: a, 3: b}, order, {})
    print('384 exhaustive leaf cases')
    rng = Random(1728)
    for _ in range(1000):
        n = rng.randrange(2, 23)
        p = rng.randrange(1, n)
        r, c = set(range(p)), set(range(p, n))
        adj = {j: rng.getrandbits(p) for j in c}
        order = rng.sample(range(n), n)
        tape = {path: {x for x in order if rng.randrange(4) == 0}
                for d in range(4) for path in product(range(2), repeat=d)}
        check(r, c, adj, order, tape)
    print('1000 stable recursive instances')
