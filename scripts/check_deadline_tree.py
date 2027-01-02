"""Binary deadline trees. Sort for the two forest calls and greedy oracle."""
from itertools import combinations, permutations, product
from check_third_deadline import greedy, samples


def check(a, r, order, links=None):
    rows = range(r)
    n = len(a)
    out = set(range(r, n))
    p = {x: i for i, x in enumerate(order)}
    support = [{y for y in out if a[y] >> x & 1} for x in rows] + [set()]

    def cap(i, j):
        diff = support[i] ^ support[j]
        third = sorted([p[y] for y in diff] + [n]*3)[2]
        return min(p[i] if i != r else n, p[j], third)

    # Vertex r denotes the source in this graph only.
    edges = [(cap(r, x), r, x) for x in rows]
    if links is None:
        links = combinations(rows, 2)
    edges += [(cap(x, z), x, z) for x, z in links]
    b = {x: cap(r, x) for x in rows}
    b.update({y: p[y] for y in out})
    parent = list(range(r+1))
    tree = [[] for _ in parent]

    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for c, x, z in sorted(edges, reverse=True):
        if root(x) != root(z):
            parent[root(x)] = root(z)
            tree[x].append((z, c))
            tree[z].append((x, c))

    w = p.copy()
    depth = {}
    dual = [0]*r + [1 << (y-r) for y in range(r, n)]
    queue = [(r, -1, n, 0)]
    while queue:
        z, prev, d, h = queue.pop()
        for x, c in tree[z]:
            if x == prev:
                continue
            w[x] = min(d, c)
            depth[x] = h+1
            queue.append((x, z, w[x], h+1))
            low = {y for y in support[x] ^ support[z] if p[y] < w[x]}
            assert len(low) <= 2
            dual[x] = sum(dual[y] for y in low)
    for c, i, j in edges:
        assert w[j] >= min(c, n if i == r else w[i])
        if i != r:
            assert w[i] >= min(c, w[j])
    early_order = sorted(order, key=lambda x: (w[x], -depth.get(x, 0), x))
    early = set(order) - greedy(dual, reversed(early_order))
    assert early == greedy(a, early_order)
    found = early & out
    for y in out - early:
        if any(w[x] == w[y] and len(greedy(a, early - {x} | {y})) == r
               for x in early):
            found.add(y)

    def reports(price):
        return out & greedy(a, sorted(order, key=lambda x: (price[x], x in rows, x)))
    old = reports(b)
    assert old <= found == reports(w) <= greedy(a, order)
    return len(old), len(found)


def run(inputs):
    total = improved = extra = 0
    for args in inputs:
        old, new = check(*args)
        total += 1
        improved += new > old
        extra += new - old
    print(total, 'cases,', improved, 'strict improvements,', extra, 'extra reports')


if __name__ == '__main__':
    run(((1, 2) + a, 2, order) for a in product(range(4), repeat=4)
        for order in permutations(range(6)))
    run(samples())
    for r in range(4, 41):
        matrix = [1 << i for i in range(r)] + [(1 << r) - (1 << i) for i in range(r)]
        order = list(range(r, 2*r)) + list(range(r))
        assert check(matrix, r, order, [(i, i+1) for i in range(r-1)]) == (3, r)
    print('chain examples passed')
