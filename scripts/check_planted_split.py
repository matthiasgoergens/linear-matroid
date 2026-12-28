"""Exhaust the reflected graph at two rows, two columns and two digits."""
from itertools import combinations, product


def connected(vertices, edges, removed=()):
    remaining = vertices.difference(removed)
    seen = {next(iter(remaining))}
    while True:
        new = seen | {b for a, b in edges if a in seen} | {a for a, b in edges if b in seen}
        new -= set(removed)
        if seen == new:
            return seen == remaining
        seen = new


def check(g=2, h=2):
    # Private arm vertices are numbered after all hubs. Vertex 0 is the root.
    groups = list(product(range(g), range(2)))
    arms = list(product(groups, range(2*h)))
    u = {arm: j for j, arm in enumerate(arms, 1+len(groups))}
    edges = {}
    for a in arms:
        edges['c', a] = (0, u[a])
        edges['p', a] = (u[a], 1+groups.index(a[0]))
    for a, b in zip(arms, arms[1:]+arms[:1]):
        edges['z', a] = (u[a], u[b])
    vertices = set(range(1+len(groups)+len(arms)))
    assert len(set(map(frozenset, edges.values()))) == len(edges)
    for pair in combinations(vertices, 2):
        assert connected(vertices, edges.values(), pair)
    count = 0
    stars = {e for e in edges if e[0] == 'c'}
    optimum = stars | {('p', (group, 0)) for group in groups}
    for word in product(range(h), repeat=g):
        tree = stars | {('p', (group, h-1-word[group[0]] if group[1] else word[group[0]])) for group in groups}
        assert len(tree) == len(vertices)-1 and connected(vertices, [edges[e] for e in tree])
        exchanges = [(b, x) for b in tree for x in edges.keys()-tree
                     if connected(vertices, [edges[e] for e in (tree-{b}) | {x}])]
        for j in range(h):
            last = {('p', (group, h+j)) for group in groups}

            def block(e):
                return e if e in last or e[0] == 'z' else e[1][0]

            for digits in product(range(h), repeat=g*h):
                def order(e):
                    tag, ((i, sign), k) = e
                    if tag != 'p':
                        return (0 if tag == 'c' else 2, 0, e)
                    if k < h:
                        return (1, 2*k, e)
                    d = digits[i*h + k-h]
                    return (1, 2*(h-1-d if sign else d)+1, e)

                active = [(b, x) for b, x in exchanges if block(b) != block(x)
                          and order(x) < order(b)]
                assert len(active) == sum(digits[i*h+j] != word[i] for i in range(g)), (word, j, digits, active)
                assert len(set(sum(active, ()))) == 2*len(active)
                # Solve the entire graph independently by Kruskal.
                parent = list(range(len(vertices)))

                def root(v):
                    while v != parent[v]:
                        v = parent[v]
                    return v

                picked = set()
                for e in sorted(edges, key=order):
                    a, b = map(root, edges[e])
                    if a != b:
                        parent[a] = b
                        picked.add(e)
                assert picked == optimum
                count += 1
    print(len(vertices), 'vertices,', len(edges), 'edges,', count, 'cases')


if __name__ == '__main__':
    check()
