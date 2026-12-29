"""Check branching minor interpolation. Direct scans stand in for batch calls."""
from collections import Counter
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy

rng = Random(998)
stats = Counter()


def divide(edges, parent):
    # Each edge is named by its endpoint farther from the original root.
    adj = {}
    for x in edges:
        for i, j in ((x, parent[x]), (parent[x], x)):
            adj.setdefault(i, []).append((j, x))

    def branch(i, p):
        return {e for j, x in adj[i] if j != p for e in ({x} | branch(j, i))}

    m = len(edges)
    for i in adj:
        parts = [{x} | branch(j, i) for j, x in adj[i]]
        if max(map(len, parts))*2 <= m+1:
            parts.sort(key=len)
            left = parts.pop()
            while 3*len(left) < m:
                left |= parts.pop()
            assert m <= 3*len(left) <= 2*m
            return left, edges-left
    raise AssertionError('missing centroid')


def check(rank, n, m, shape):
    labels = list(range(n))
    rng.shuffle(labels)
    state = [tuple(rng.randrange(3) for _ in labels)]
    parent, touched = {}, {}
    for x in range(1, m+1):
        y = {'path': x-1, 'star': 0, 'mixed': rng.randrange(x)}[shape]
        parent[x] = y
        k = touched[x] = rng.randrange(n)
        s = list(state[y])
        t = s[k] = (s[k]+rng.randrange(1, 3)) % 3
        stats[(state[y][k], t)] += 1
        state.append(tuple(s))

    def C(x):
        return {i for i in labels if state[x][i] == 2}

    def P(x):
        return {i for i in labels if state[x][i] == 1}

    def solve(c, p):
        return scan(rank, c, [i for i in labels if i in p])

    answers = [solve(C(x), P(x)) for x in range(m+1)]
    guesses = [scan(rank, C(x), rng.sample(sorted(P(x)), len(P(x)))) for x in range(m+1)]
    known = {0: answers[0]}

    def build(edges):
        v = rng.choice(sorted(edges))
        if len(answers[v]-guesses[v]) <= int(len(edges)**.25):
            known[v] = answers[v]
        else:
            stats['overflow'] += 1
        if len(edges) == 1:
            return edges, []
        return edges, [build(g) for g in divide(edges, parent)]

    def fill(edges, x):
        D = {touched[i] for i in edges}
        old = P(x)-D
        frozen = C(x)-D
        U, F = solve(frozen, old), solve(frozen | D, old)
        assert F <= known[x] & old <= U and len(U-F) <= len(D)
        pool = (U-F) | D
        stats['regions'] += 1
        stats['gap'] += len(U-F)
        for i in edges:
            assert P(i)-D == old and C(i)-D == frozen
            assert F | solve(C(i) | F, pool & P(i)) == answers[i]
            stats['answered'] += 1

    def visit(node, x):
        edges, children = node
        anchors = [s & known.keys() for s, _ in children]
        if children and all(anchors):
            for child, a in zip(children, anchors):
                visit(child, min(a))
        else:
            fill(edges, x)

    visit(build(set(parent)), 0)


if __name__ == '__main__':
    for instance in range(160):
        n = 8 if instance % 2 else 15
        cols = [rng.randrange(128) for _ in range(n)]
        def binary(s):
            return len(greedy(cols, (), s))
        for shape in ('path', 'star', 'mixed'):
            check(vamos if n == 8 else binary, n, 63, shape)
    assert stats['answered'] == 160*3*63 and stats['overflow'] and stats['gap']
    print(stats)
