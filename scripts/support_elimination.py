"""Block elimination using comparisons only through less. Structural work is free."""
from functools import cmp_to_key

from check_batch_repair import scan
from predecessor_forest import compress
from transpose_forest import solve as transpose


def ancestors(seeds, prior):
    seen, todo = set(seeds), list(seeds)
    while todo:
        new = prior[todo.pop()] - seen
        seen.update(new)
        todo.extend(new)
    return seen


def minimal(rank, x, d, support):
    t = support.copy()
    assert rank(d | t | {x}) == rank(d | t)
    for b in support:
        a = d | (t - {b})
        if rank(a | {x}) == rank(a):
            t.remove(b)
    return t


def solve(rank, rows, prior, support, blocks, less, rng, trace=None):
    """blocks partitions rows in elimination order. Small boundaries use insertion."""
    B, D = rows.copy(), {x: d.copy() for x, d in prior.items()}
    T = {x: s.copy() for x, s in support.items()}
    fixed = set()
    key = cmp_to_key(lambda x, y: 0 if x == y else (-1 if less(x, y) else 1))
    for U in blocks:
        assert U and U <= B
        R = B - U
        X = {x for x in T if T[x] & U}
        S = set().union(*(T[x] for x in X)) - U
        local = U | X
        base = fixed | R
        project = lambda a: rank(base | a) - rank(base)
        deps = {x: ancestors(D[x], D) & local for x in local}
        short = {x: minimal(project, x, deps[x], T[x] & U) for x in X}
        if all(len(t) <= 2 for t in short.values()):
            method = 'pairs'
            W = compress(project, U, deps, less, rng)
        elif all(sum(b in t for t in short.values() if len(t) > 1) <= 2 for b in U):
            method = 'transpose'
            W = transpose(project, U, short, less, rng)
        else:
            method = 'sort'
            W = scan(project, set(), sorted(local, key=key))
        assert len(W) == len(U) == project(W)
        spare = local - W
        # The fundamental circuit of x in the solved projection is cheaper.
        new = {}
        for x in spare:
            circuit = {y for y in W if project((W-{y}) | {x}) == len(U)}
            new[x] = ancestors(D[x] | circuit, D)
            h = fixed | new[x] | S
            assert rank(h | {x}) == rank(h)
        fixed.update(W)
        D.update(new)
        for x in W:
            D.pop(x)
            T.pop(x, None)
        for d in D.values():
            d.difference_update(W)

        # Retain a sorted list of at most |S| candidates. A discarded
        # name may still occur in other certificates. Substitute its proof.
        pending = []
        for y in spare:
            ordered = sorted(pending + [y], key=key)
            pending, p = [], set()
            for x in ordered:
                p.update(D[x])
                a = fixed | p
                if rank(a | {x}) == rank(a):
                    for d in D.values():
                        if x in d:
                            d.remove(x)
                            d.update(p)
                    D.pop(x)
                    T.pop(x, None)
                else:
                    D[x] = p.copy()
                    T[x] = minimal(rank, x, a, S)
                    pending.append(x)
                    p.add(x)
            assert len(pending) <= len(S)
        if trace is not None:
            trace(method, U, S, W, set(pending), fixed, R, D, T)
        B = R
    assert not B
    return fixed
