"""Small exhaustive reference for the binary splitter-union forest rule."""
from itertools import combinations, permutations, product


def normalize(rows, order):
    """Drop constants and duplicate/complement columns, retaining cheapest."""
    cols = []
    for j in order:
        bits = tuple((row >> j) & 1 for row in rows)
        if len(set(bits)) <= 1:
            continue
        if bits[0]:
            bits = tuple(1 - b for b in bits)
        if all(bits != old[1] for old in cols):
            cols.append((j, bits))
    return cols


def dsu(n):
    p = list(range(n))
    def find(x):
        while p[x] != x:
            p[x] = p[p[x]]
            x = p[x]
        return x
    def join(a, b):
        a, b = find(a), find(b)
        if a == b:
            return False
        p[b] = a
        return True
    return find, join


def reference(rows, order):
    cols = normalize(rows, order)
    m = len(cols)
    if not m:
        return set(), 0
    # A vertex chooses one side of each split. It is feasible iff every
    # pair of chosen sides has a common row.
    vertices = []
    for mask in range(1 << m):
        if all(any(cols[j][1][i] == ((mask >> j) & 1) and
                       cols[k][1][i] == ((mask >> k) & 1)
                       for i in range(len(rows)))
               for j in range(m) for k in range(j)):
            vertices.append(mask)
    # Normalize may complement columns, so recover each row's side bit from
    # the normalized column itself.
    terminals = {sum(bits[i] << k for k, (_, bits) in enumerate(cols))
                 for i in range(len(rows))}
    assert terminals <= set(vertices)
    edges = []
    for v in vertices:
        for k, (label, _) in enumerate(cols):
            w = v ^ (1 << k)
            if w in vertices and v < w:
                edges.append((v, w, label, k))

    def forest(contract_terminals):
        _, join = dsu(1 << m)
        if contract_terminals:
            root = min(terminals)
            for t in terminals:
                join(root, t)
        rank = {label: i for i, label in enumerate(order)}
        ordered = sorted(edges, key=lambda e: (-rank[e[2]], e[0], e[1], e[3]))
        chosen = []
        for a, b, label, _ in ordered:
            if join(a, b):
                chosen.append((a, b, label))
        return chosen

    first, second = forest(False), forest(True)
    return {e[2] for e in first if e not in second}, len(edges)


def direct_refinement(rows, order):
    """Direct count: each crossing clique contributes its column count."""
    cols = normalize(rows, order)
    graph = {j: set() for j, _ in cols}
    for (a, x), (b, y) in combinations(cols, 2):
        if all(any(((r >> a) & 1) == u and ((r >> b) & 1) == v
                   for r in rows) for u, v in product((0, 1), repeat=2)):
            graph[a].add(b)
            graph[b].add(a)
    # Enumerate every crossing clique, including singleton cliques.
    cliques = set()
    vs = list(graph)
    for mask in range(1, 1 << len(vs)):
        c = frozenset(vs[i] for i in range(len(vs)) if mask >> i & 1)
        if all(b in graph[a] for a, b in combinations(c, 2)):
            cliques.add(c)
    pair_first_differences = set()
    for x, y in combinations(rows, 2):
        for j in order:
            if (x ^ y) >> j & 1:
                pair_first_differences.add(j)
                break
    return sum(map(len, cliques)), pair_first_differences


def main():
    checked = 0
    # Every binary table through 4 rows and 3 columns, and every column order.
    for nr in range(1, 5):
        for nc in range(1, 4):
            for table in product(range(1 << nr), repeat=nc):
                rows = tuple(sum(((table[j] >> i) & 1) << j for j in range(nc))
                             for i in range(nr))
                for order in permutations(range(nc)):
                    labels, edge_count = reference(rows, order)
                    expected_count, expected_labels = direct_refinement(rows, order)
                    assert edge_count == expected_count, (rows, order, edge_count, expected_count)
                    assert labels == expected_labels, (rows, order, labels, expected_labels)
                    checked += 1
    # Explicit four-row crossing: both columns realize all four patterns.
    rows = (0, 1, 2, 3)
    for order in permutations(range(2)):
        labels, edge_count = reference(rows, order)
        expected_count, expected_labels = direct_refinement(rows, order)
        assert edge_count == expected_count == 4
        assert labels == expected_labels
        checked += 1
    print(f"passed {checked} exhaustive table/order checks")


if __name__ == '__main__':
    main()
