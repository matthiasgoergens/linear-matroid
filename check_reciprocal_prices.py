"""Exhaust all forward exchange graphs on two labelled triples and all orders."""
from itertools import permutations


def check(edges, order, seen):
    rank = {x: i for i, x in enumerate(order)}
    left, right = {}, {}
    for x, y in edges:
        left.setdefault(y, []).append(x)
        right.setdefault(x, []).append(y)
    f = {y: max(xs, key=rank.get) for y, xs in left.items()}
    g = {x: min(ys, key=rank.get) for x, ys in right.items()}
    counts = (edges, tuple(sorted(f.values())), tuple(sorted(g.values())))
    assert seen.setdefault(counts, (f, g)) == (f, g)
    root = {}
    for y in left:
        z = y
        while g[f[z]] != z:
            assert rank[g[f[z]]] < rank[z]
            z = g[f[z]]
        root[y] = z
    roots = set(root.values())
    assert roots == {y for y in left if g[f[y]] == y}

    def stab(pairs):
        hits = []
        for x, y in sorted(pairs, key=lambda edge: rank[edge[1]]):
            if not hits or hits[-1] < rank[x]:
                hits.append(rank[y] - 1)
        return hits

    gaps = stab((f[i], i) for i in roots)
    assert len(gaps) == len(stab(edges))
    q = {i: next(t for t in gaps if t >= rank[f[i]]) for i in roots}
    p = {y: q[root[y]] for y in left}
    p.update({x: min(p[y] for y in ys) for x, ys in right.items()})
    for x, y in edges:
        assert rank[x] <= p[x] <= p[y] < rank[y]
        assert rank[x] <= rank[f[root[y]]] < rank[root[y]] <= rank[y]
        if x in f.values() and f[g[x]] == x and g[x] != root[y]:
            assert rank[x] < rank[f[root[y]]] and q[g[x]] <= q[root[y]]
    return len(roots), len(set(f.values())), len(set(g.values()))


def main():
    seen = {}
    cases = 0
    for order in permutations(range(6)):
        possible = [(x, y) for x in range(3) for y in range(3, 6)
                    if order.index(x) < order.index(y)]
        for mask in range(1 << len(possible)):
            check(tuple(e for j, e in enumerate(possible) if mask >> j & 1),
                  order, seen)
            cases += 1
    print(cases, "ordered graphs,", len(seen), "distinct records")
    t = 64
    edges = [(x, t+x) for x in range(t)] + [(x, t+x+1) for x in range(t-1)]
    order = list(range(t)) + list(reversed(range(t, 2*t)))
    assert check(tuple(edges), order, {}) == (1, t, t-1)


if __name__ == "__main__":
    main()
