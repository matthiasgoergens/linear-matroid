"""Deletion to width three. Check the output by replaying a fill order
on the induced subgraph of the original graph, with no charged vertices.
"""
from collections import Counter
from itertools import combinations
from random import Random


def wt(d):
    return (0, 0, 0, 10, 15)[d] if d < 5 else 3*d + 4


def stats(g):
    d = max(map(len, g.values()))
    reg = min(map(len, g.values())) == d
    reserve = {3: 12, 4: 7 if reg else 12, 5: 6 if reg else 7}.get(d, 6)
    return d, reg, sum(wt(len(a)) for a in g.values()), reserve


def eliminate(g, v, fill):
    nbrs = g.pop(v)
    for x in nbrs:
        g[x].remove(v)
        if fill:
            g[x].update(nbrs - {x})


def cores(g, order):
    while (v := next((x for x, a in g.items() if len(a) < 3), None)) is not None:
        eliminate(g, v, True)
        order.append(v)
    while g:
        todo = {next(iter(g))}
        comp = {}
        while todo:
            v = todo.pop()
            comp[v] = g.pop(v)
            todo.update(comp[v] - comp.keys())
        yield comp


def visit(g, order, dropped, counts):
    d, reg, mass, saved = stats(g)
    if len(g) <= 4 or (len(g) == 5 and mass < 5*15):
        order.extend(sorted(g, key=lambda v: len(g[v])))
        return
    x = next(v for v, a in g.items() if len(a) == d and
             (reg or any(len(g[y]) < d for y in a)))
    counts['regular' if reg else 'boundary'] += 1
    dropped.add(x)
    neighbours = g[x]
    eliminate(g, x, False)
    children = list(cores(g, order))
    if len(children) > 1:
        counts['splits'] += 1
    loss = mass - saved
    for c in children:
        dc, rc, mc, sc = stats(c)
        assert dc <= d
        if rc and dc == d:
            assert neighbours.isdisjoint(c)
            counts['regular restart'] += 1
        loss -= mc - sc
        visit(c, order, dropped, counts)
    assert loss >= 40


def check(n, edges, counts):
    g = {i: set() for i in range(n)}
    for i, j in edges:
        g[i].add(j)
        g[j].add(i)
    order, dropped = [], set()
    for c in cores({x: a.copy() for x, a in g.items()}, order):
        visit(c, order, dropped, counts)
    m = sum(map(len, g.values())) // 2
    assert 100*len(dropped) <= 19*m
    for v in dropped:
        eliminate(g, v, False)
    for v in order:
        assert len(g[v]) <= 3
        eliminate(g, v, True)
    assert not g
    counts['graphs'] += 1


if __name__ == '__main__':
    counts = Counter()
    pairs = list(combinations(range(6), 2))
    for mask in range(1 << len(pairs)):
        check(6, (e for i, e in enumerate(pairs) if mask >> i & 1), counts)
    cross = [(i, j) for i in range(4) for j in range(4, 8)]
    for mask in range(1 << len(cross)):
        check(8, (e for i, e in enumerate(cross) if mask >> i & 1), counts)
    for k in range(4, 9):
        # k copies of K_(k,k) with one edge subdivided per copy.
        # Deleting the common hub can restart k regular components.
        d = k
        edges = []
        for j in range(k):
            a = 1+j*(2*d+1)
            b = a+d
            edges.extend((i, h) for i in range(a,b) for h in range(b,b+d)
                         if (i,h) != (a,b))
            edges.extend([(a,b+d),(b,b+d),(0,b+d)])
        check(1+k*(2*d+1), edges, counts)
    rng = Random(519)
    for _ in range(2000):
        n = rng.randrange(7, 80)
        p = rng.uniform(2, 9)/n
        check(n, (e for e in combinations(range(n), 2) if rng.random() < p), counts)
    print(counts)
