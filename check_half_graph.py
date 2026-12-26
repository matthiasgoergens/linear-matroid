"""Field examples for both branches of HALF_GRAPH.md. No external libraries."""
from itertools import combinations
from random import Random

P = 1000003


def reduce_rows(rows, n):
    a = [list(r) for r in rows]
    rank = 0
    for j in range(n):
        r = next((i for i in range(rank, len(a)) if a[i][j]), None)
        if r is None:
            continue
        a[r], a[rank] = a[rank], a[r]
        m = pow(a[rank][j], -1, P)
        row = a[rank] = [v*m % P for v in a[rank]]
        for i, x in enumerate(a):
            if i != rank and x[j]:
                a[i] = [(v - x[j]*w) % P for v, w in zip(x, row)]
        rank += 1
    return rank, a


def rank(a, rows, cols):
    return reduce_rows([[a[i][j] for j in cols] for i in rows], len(cols))[0]


def check_switch(k, blocks):
    n = k*blocks
    # Off the zero blocks: a product of two Vandermonde matrices.
    a = [[sum(pow((1+i)*(1+j), d, P) for d in range(k)) % P
          if i//k <= j//k else 0 for j in range(n)] for i in range(n)]
    assert all(bool(a[i][j]) == (i//k <= j//k) for i in range(n) for j in range(n))
    for i in range(1, blocks):
        early = range(i*k)
        two = range((i-1)*k, (i+1)*k)
        assert rank(a, early, two) == k
        assert rank(a, range((i-1)*k, (i+1)*k), two) == 2*k
    r, b = reduce_rows([row + [int(i == j) for j in range(n)]
                        for i, row in enumerate(a)], n)
    assert r == n
    inv = [row[n:] for row in b]
    assert all(not inv[i][j] or j//k in (i//k, i//k+1)
               for i in range(n) for j in range(n))
    # BFS in the new fundamental graph, beginning at old basis element 0.
    graph = [set() for _ in range(2*n)]
    for i, row in enumerate(inv):
        for j, x in enumerate(row):
            if x:
                graph[n+i].add(j)
                graph[j].add(n+i)
    dist, queue = {0: 0}, [0]
    for v in queue:
        for w in graph[v]:
            if w not in dist:
                dist[w] = 1+dist[v]
                queue.append(w)
    assert len(dist) == 2*n and dist[n-1] >= blocks-1


def check_stair(h):
    rng = Random(177)
    a = [[rng.randrange(1, P) if i <= j else 0 for j in range(h)] for i in range(h)]
    checks = 0
    for m in range(1, h+1):
        for rows in combinations(range(h), m):
            for cols in combinations(range(h), m):
                allowed = all(i <= j for i, j in zip(rows, cols))
                assert (rank(a, rows, cols) == m) == allowed
                checks += 1
    return checks


if __name__ == '__main__':
    for k in range(1, 9):
        for d in (2, 3, 5, 9):
            check_switch(k, d)
    print('32 basis switches and', check_stair(8), 'staircase basis tests passed')
