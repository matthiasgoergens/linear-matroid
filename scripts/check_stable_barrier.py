"""Enumerate small stable batches by two Kruskal runs on a multigraph."""
from itertools import combinations, permutations


def kruskal(vertices, endpoints, order):
    parent = list(range(vertices))

    def root(i):
        while i != parent[i]:
            i = parent[i]
        return i

    tree = set()
    for edge in order:
        a, b = endpoints[edge]
        u, v = root(a), root(b)
        if u != v:
            parent[u] = v
            tree.add(edge)
    assert len(tree) == vertices - 1
    return tree


def check(m):
    # Outsider i and row i+r share a path segment or a leaf.
    path = [(i, i+1) for i in range(m)]
    targets = [m]*m + list(range(1, m))
    leaves = list(range(m+1, 3*m))
    outside = path + list(zip(leaves, targets))
    basis = path + [(leaf, 0) for leaf in leaves]
    r = len(basis)
    rows = list(range(r, 2*r))
    probes, data, dummies = range(m), range(m, 2*m), range(2*m, r)

    def tree(order):
        return kruskal(r+1, outside+basis, order)

    orders = tests = 0
    for slots in combinations(range(2*m), m):
        for perm in permutations(data):
            rest = iter(perm)
            sequence = dict(zip(slots, probes))
            xs = list(dummies) + [sequence[j] if j in sequence else next(rest)
                                  for j in range(2*m)]
            assert tree(xs + rows) == set(xs)
            orders += 1
            union_a, union_c = set(), set()
            for size in range(m+1):
                for subset in combinations(rows, size):
                    a = set(subset)
                    # Force B-A first to contract it, then restore A at its price.
                    forced = [b for b in rows if b not in a]
                    c = tree(forced + xs + list(subset)) & set(xs)
                    # Optimise on B union C in the original order.
                    displaced = set(rows) - tree([x for x in xs if x in c] + rows)
                    tests += 1
                    if displaced == a:
                        assert {b-r for b in a} == c
                        union_a.update(a)
                        union_c.update(c)

            expected = set(data) | set(dummies) | {i for i in probes if slots[i]-i <= i}
            assert union_c == expected and union_a == {r+x for x in expected}
    return orders, tests


if __name__ == '__main__':
    for m in (2, 3):
        orders, tests = check(m)
        print(f'm={m}, {orders} orders, {tests} batch tests')
