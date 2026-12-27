"""Check the combinatorial spanner steps of BANDWIDTH.md using explicit graphs."""
from collections import deque
from itertools import combinations
from random import Random


def dist(edges, x):
    d = {x: 0}
    q = deque([x])
    while q:
        u = q.popleft()
        for v in edges[u]:
            if v not in d:
                d[v] = d[u]+1
                q.append(v)
    return d


def graph(vertices, pairs):
    g = {v: set() for v in vertices}
    for x, y in pairs:
        g[x].add(y)
        g[y].add(x)
    return g


def packing(rows, cols, g, i, t):
    sub = graph(rows | cols, ((x,y) for x in rows for y in g[x]))
    ds = {y: dist(sub, y) for y in g[i]}
    for j in range(len(ds), -1, -1):
        for a in combinations(ds, j):
            if all(ds[y].get(z, 8*t+1) > 8*t for y,z in combinations(a, 2)):
                return j
    raise AssertionError


def coins(rows, cols, g, t):
    totals = [0, 0]
    for j in range(len(rows)+1):
        for sample in combinations(rows, j):
            s = set(sample)
            outside = sum(packing(s, cols, g, i, t) for i in rows-s)
            inside = sum(packing(s-{i}, cols, g, i, t) for i in s)
            assert inside <= 2*len(g)
            totals[0] += outside
            totals[1] += inside
    assert totals[0] == totals[1]
    return 2**len(rows)


def spanner(rows, cols, edges, t, depth, rng):
    if not rows or not cols or not depth:
        return edges, 1
    s = {x for x in rows if rng.randrange(2)}
    sub, r = spanner(cols, s, {(y,x) for x,y in edges if x in s}, t, depth-1, rng)
    f = graph(s | cols, sub)
    a = 8*t*r
    h = 8*(2*t*a-1).bit_length()
    shifts = {}
    for v in f:
        shifts[v] = 0
        while shifts[v] < h and rng.randrange(2):
            shifts[v] += 1
    assigned = {}
    for y in cols:
        d = dist(f, y)
        assigned[y] = max(d, key=lambda v: (shifts[v]-(d[v]+a-1)//a, v))
        assert d[assigned[y]] <= a*h
    answer = {(y,x) for x,y in sub}
    # Simulate the sparse extrema output, one witness per positive pair.
    positive = {}
    for x,y in edges:
        if x not in s:
            positive[x,assigned[y]] = y
    answer.update((x,y) for (x,_),y in positive.items())
    out = graph(rows | cols, answer)
    assert answer <= edges
    for x in rows:
        d = dist(out, x)
        assert all(d[y] <= 1+2*a*h for u,y in edges if u == x)
    return answer, 1+2*a*h


def proxies(n, rng, buckets):
    # Hidden choices can be made independently within each incident list.
    anchors = sorted(rng.sample(range(n), n//8))
    pairs = {}
    t = 15
    for x in range(n):
        if x in anchors or not anchors[0] < x < anchors[-1]:
            continue
        lo = [a for a in anchors if a < x]
        hi = [a for a in anchors if a > x]
        if rng.randrange(2):
            pairs[x] = lo[-1], rng.choice(hi)
        else:
            pairs[x] = rng.choice(lo), hi[0]
    lower, upper = {}, {}
    charge = 0
    for side in (0, 1):
        for a in anchors:
            group = sorted(x for x in pairs if pairs[x][side] == a)
            if not group:
                continue
            size = (len(group)+buckets-1)//buckets
            charge += size
            for j in range(0, len(group), size):
                chunk = group[j:j+size]
                for x in chunk:
                    if side == 0:
                        upper[x] = chunk[-1]
                    else:
                        lower[x] = chunk[0]
    assert sum(min(x-a,b-x) <= t and max(x-max(a,lower[x]),min(b,upper[x])-x) > t
               for x,(a,b) in pairs.items()) <= charge
    return len(pairs)


if __name__ == '__main__':
    rng = Random(1842)
    flips = saved = tests = labels = 0
    for n in (8, 12, 40, 96):
        rows = set(range(0, n, 2))
        cols = set(range(n))-rows
        for t in (1, 3, 6, 10):
            for _ in range(10):
                edges = {(x,y) for x in rows for y in cols
                         if abs(x-y) <= t and rng.random() < .8}
                if n <= 12:
                    flips += coins(rows, cols, graph(rows | cols, edges), t)
                result, _ = spanner(rows, cols, edges, t, 2*(2*t-1).bit_length(), rng)
                saved += len(edges)-len(result)
                tests += 1
    for _ in range(100):
        labels += proxies(512, rng, 4)
    assert saved
    print(tests, 'graphs,', flips, 'sample masks,', saved, 'omitted edges,', labels, 'proxy labels')
