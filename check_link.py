"""Test links in the possible-exchange graph by enumerating all ideals."""
from itertools import combinations
from random import Random

from check_boundary import greedy
from check_cyclic_split import subsets


def graph(cols, pred):
    e = set(range(len(cols)))
    g = [set() for _ in e]
    rank = {s: len(greedy(cols, (), s)) for s in subsets(e)
            if all(pred[x] <= s for x in s)}
    for s in rank:
        for x, y in combinations([v for v in e-s if pred[v] <= s], 2):
            if rank[s | {x}] + rank[s | {y}] > rank[s] + rank[s | {x, y}]:
                g[x].add(y)
                g[y].add(x)
    return g


def connected(g, vertices):
    seen = set()
    pending = {min(vertices)}
    while pending:
        v = pending.pop()
        seen.add(v)
        pending.update((g[v] & vertices) - seen)
    return seen == vertices


def check(cols, pred):
    g = graph(cols, pred)
    if all(not (g[x] & g[y]) for x, link in enumerate(g) for y in link):
        assert all(len(link) <= 1 for link in g)
    for x, link in enumerate(g):
        if link:
            assert connected(g, link), (cols, pred, g, x)
    for x, link in enumerate(g):
        for y in link:
            vertices = {z for z in link if y not in pred[z] and z not in pred[y]}
            if not connected(g, vertices):
                return x, y, vertices, g


if __name__ == '__main__':
    # Deleting the vertices comparable to a chosen neighbour can disconnect
    # an otherwise connected link. Here the link of 1 is the path 3-0-2-4.
    path = graph([3, 2, 1, 3, 2], [set(), set(), set(), {2}, {0}])
    assert path[1] == {0, 2, 3, 4} and connected(path, path[1])
    assert not connected(path, path[1] - {2})  # only 2 is comparable to 3
    rng = Random(3721)
    failures = 0
    for i in range(10000):
        n = rng.randint(4, 10)
        d = rng.randint(1, n-1)
        cols = [rng.randrange(1, 1 << d) for _ in range(n)]
        rate = rng.random()**2
        pred = []
        for x in range(n):
            p = {y for y in range(x) if rng.random() < rate}
            pred.append(p.union(*(pred[y] for y in p)))
        result = check(cols, pred)
        if result:
            failures += 1
    print('10000 cases, disconnected filtered links', failures)
