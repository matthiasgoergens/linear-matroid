"""Check only the claimed comparisons. Integers are hidden ranks in the oracle.
The final sweep uses the resulting partial order, not those ranks.
"""
from collections import Counter
from random import Random
from check_band_sweep import sweep, ball, closure

rng = Random(4421)
stats = Counter()
K = 32


def reach(V, E):
    out = {x: {x} for x in V}
    for x, y in E:
        assert x < y
        out[x].add(y)
    for v in V:
        for x in V:
            if v in out[x]:
                out[x].update(out[v])
    return out


def transpose(V, E):
    return {x: {y for y in V if x in E[y]} for x in V}


def select(V, E, row, col, A, B, k):
    N = len(V)
    degree = Counter(x for e in E for x in e)
    load = Counter(A + B)
    forced = {x for x in V if degree[x]*N > 32*len(E) or load[x]*N > 32*len(A)}
    lists = [(v, set(order(R[v])[:k])) for v in V for R, order in
             [(row, sorted), (col, lambda l: sorted(l, reverse=True))] if len(R[v]) >= k]
    while True:
        base = set(rng.sample(sorted(V), N//4))
        keep = forced | base | {v for v, l in lists if not l & base}
        if len(keep) <= N//2:
            return keep | set(rng.sample(sorted(V-keep), N//2-len(keep)))


def compress(V, E, S, k):
    row = reach(V, E)
    col = transpose(V, row)
    a = {v: min(row[v] & S, default=None) for v in V}
    b = {v: max(col[v] & S, default=None) for v in V}
    F = set()

    def link(x, y):
        if x is not None and y is not None and x != y:
            assert x in S and y in S and x < y
            F.add((x, y))

    for x, y in E:
        link(a[x], a[y])
        link(b[x], b[y])
    M, L = a, b
    for _ in range(k):
        pred = {w: set() for w in V}
        succ = {w: set() for w in V}
        for x, y in E:
            if M[x] is not None:
                pred[y].add(M[x])
            if L[y] is not None:
                succ[x].add(L[y])
        M = {w: max(pred[w], default=None) for w in V}
        L = {w: min(succ[w], default=None) for w in V}
        for w in V:
            for u in pred[w]:
                link(u, M[w])
            for u in succ[w]:
                link(L[w], u)
        if not any(pred.values()) and not any(succ.values()):
            break
    for w in V:
        assert M[w] is None or M[w] <= w
        assert L[w] is None or w <= L[w]
        link(M[w], L[w])
    assert len(F) <= (2*k+2)*len(E)+len(V)
    nxt = reach(S, F)
    # Check the complementary statement for every dropped pair.
    adj = {x: set() for x in V}
    for x, y in E:
        adj[x].add(y)
    for x in V:
        short = ball(adj, x, V-S, 2*k-1)
        for y in row[x]:
            if b[y] not in nxt.get(a[x], set()):
                assert x not in S and y not in S and y in short
                assert not (row[x] & col[y] & S)
    return a, b, F, nxt


def prepare(n, edges):
    V, E = set(range(n)), edges
    row = reach(V, E)
    paths = [{y: None for y in row[x]} for x in range(n)]
    A, B = {}, {}
    a = b = list(range(n))
    known = [set() for _ in V]
    low = [set() for _ in V]
    i = 0
    while True:
        stats['levels'] += 1
        A[i], B[i] = a, b
        for x in range(n):
            if a[x] is not None:
                known[x].add(a[x])
            if b[x] is not None:
                known[b[x]].add(x)
        for x, y in E:
            known[x].add(y)
        terminal = len(V) < K
        if not terminal:
            S = select(V, E, row, transpose(V, row), a, b, K)
            U, W, F, nxt = compress(V, E, S, K)
            na = [U.get(x) for x in a]
            nb = [W.get(x) for x in b]
        for x in range(n):
            for y, level in paths[x].items():
                if level is None:
                    assert b[y] in row[a[x]]
                    if terminal or nb[y] not in nxt.get(na[x], set()):
                        paths[x][y] = i
                        low[x].add(y)
                        low[y].add(x)
        for x in range(n):
            for y in ball(low, x, set(range(n)), 4):
                for p in (a, b):
                    u, v = p[x], p[y]
                    if u is not None and v is not None:
                        known[min(u,v)].add(max(u,v))
        if terminal:
            return paths, A, B, closure(known)
        V, E, row, a, b = S, F, nxt, na, nb
        i += 1


def bridge_example():
    # Each path vertex has an off-path retained predecessor and successor.
    # No retained vertex lies on a path between the two endpoints.
    n = 2*K+1
    V = set(range(4*n))  # isolated padding for exact halving
    E = {(3*i+1, 3*i+4) for i in range(n-1)}
    E |= {(3*i+j, 3*i+j+1) for i in range(n) for j in (0,1)}
    S = {x for x in range(3*n) if x % 3 != 1}
    assert 2*len(S) == len(V)
    a, b, F, nxt = compress(V, E, S, K)
    assert not (reach(V, E)[1] & transpose(V, reach(V,E))[3*n-2] & S)
    assert b[3*n-2] in nxt[a[1]]
    stats['forced bridge'] += 1


if __name__ == '__main__':
    bridge_example()
    for _ in range(90):
        n = rng.randrange(32, 142)
        edges = {tuple(sorted(rng.sample(range(n), 2))) for _ in range(2*n)}
        if rng.randrange(2):
            edges.update((i,i+1) for i in range(n-1) if rng.random() < 0.9)
        for E in (edges, {(n-1-y,n-1-x) for x,y in edges}):
            prep = prepare(n, E)
            for _ in range(10):
                weight = [rng.randrange(10) for _ in range(n)]
                weight[rng.randrange(n)] += n
                sweep(prep, weight, rng.randrange(1, 14))
                stats['trials'] += 1
    print(dict(stats))
