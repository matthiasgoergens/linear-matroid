"""Check the sweep using only the order learned in the prescribed preparation.

Labels are numbered in true order for the simulated oracle. The cover
algorithm orders nominees by their known predecessors, never their IDs.
"""
from collections import Counter
from itertools import combinations
from random import Random

rng = Random(881)
stats = Counter()


def closure(edges):
    reach = [s | {i} for i, s in enumerate(edges)]
    for k, row in enumerate(reach):
        for r in reach:
            if k in r:
                r.update(row)
    return reach


def ball(adj, v, allowed, radius):
    seen = {v}
    for _ in range(radius):
        seen |= {w for u in seen for w in adj[u] if w in allowed}
    return seen


def prepare(n, edges, level, r):
    labels = set(range(n))
    adj = [set() for _ in labels]
    out = [set() for _ in labels]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
        out[u].add(v)
    reach = closure(out)
    paths = [{} for _ in labels]
    A, B = {}, {}
    for i in set(level):
        lo = {v for v in labels if level[v] <= i}
        hi = {v for v in labels if level[v] >= i}
        for v in lo:
            for y in ball(out, v, lo, r):
                paths[v][y] = min(paths[v].get(y, i), i)
        A[i] = [min(reach[v] & hi, default=None) for v in labels]
        B[i] = [max((u for u in hi if v in reach[u]), default=None) for v in labels]
    known = [s.copy() for s in out]
    for i in A:
        lo = {v for v in labels if level[v] <= i}
        hi = {v for v in labels if level[v] >= i}
        for v in labels:
            for u in hi:
                if u in reach[v]:
                    known[A[i][v]].add(u)
                if v in reach[u]:
                    known[u].add(B[i][v])
        for v in lo:
            for w in ball(adj, v, lo, 4*r):
                for values in (A[i], B[i]):
                    u, t = values[v], values[w]
                    if u is not None and t is not None:
                        known[min(u,t)].add(max(u,t))
    P = closure(known)
    assert all(v <= w for v in labels for w in P[v])
    return paths, A, B, P


def median(keys, weight, rank):
    total = sum(weight[y] for y in keys)
    left = 0
    for y in sorted(keys, key=rank):
        left += weight[y]
        if 2*left >= total:
            return rank(y)
    raise AssertionError('empty row')


def sweep(prepared, weight, k):
    paths, A, B, P = prepared
    mass = lambda xs: sum(weight[y] for y in xs)
    total = sum(weight)
    rank = lambda v: -len(P[v]) if v is not None else -len(P)-1
    active = {z for z, row in enumerate(paths) if k*mass(row) >= total}
    original = active.copy()
    charged = set()
    tests = set()
    while active:
        i, s = min((median(paths[z], weight, paths[z].get), z) for z in active)
        low = {y for y, c in paths[s].items() if c <= i}
        b = lambda y: rank(B[i][y])
        cut = median(low, weight, b)
        chunk = {y for y in low if b(y) <= cut}
        assert 4*k*mass(chunk) >= total and not charged & chunk
        charged |= chunk
        q = next(B[i][y] for y in chunk if b(y) == cut)
        contacts = {z for z in active if paths[z].keys() & chunk}
        early = {z for z in contacts if any(paths[z][y] <= i for y in paths[z].keys() & chunk)}
        v = max((A[i][z] for z in early), key=rank)
        assert v is not None
        assert all(v in P[z] for z in early)
        assert all(q in P[z] for z in contacts - early)
        for t in (v,q):
            if t is not None:
                assert 4*k*mass(P[t]) >= total
                tests.add(t)
        stats['high only'] += len(contacts - early)
        stats['absent'] += q is None
        stats['rounds'] += 1
        active -= contacts
    assert len(tests) <= 8*k
    assert all(P[z] & tests for z in original)
    stats['trials'] += 1


def main():
    for _ in range(400):
        n = rng.randrange(5, 31)
        edges = [(u,v) for u,v in combinations(range(n), 2) if rng.random() < 3/n]
        # Arbitrary levels test the covering argument independently of cost.
        level = [rng.randrange(6) for _ in range(n)]
        r = rng.randrange(1, 6)
        for reverse in (False, True):
            if reverse:
                edges = [(n-1-v,n-1-u) for u,v in edges]
                level.reverse()
            prep = prepare(n, edges, level, r)
            for _ in range(8):
                weight = [rng.randrange(8) for _ in range(n)]
                weight[rng.randrange(n)] += rng.randrange(1, 60)
                sweep(prep, weight, rng.randrange(1, 12))
    assert stats['high only'] and stats['absent']
    print(dict(stats))


if __name__ == '__main__':
    main()
