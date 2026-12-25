"""Two graphic forests for matroids with at most two active rows per outsider.

The graph solver implements Boruvka and Karger filtering. It scans each
path in place of the theoretical shared maxima algorithm.
"""
from collections import defaultdict


def adjacency(edges, labels):
    adj = defaultdict(list)
    for e in labels:
        a, b = edges[e]
        adj[a].append((b, e))
        adj[b].append((a, e))
    return adj


def path(adj, a, b):
    # Both vertices and labels matter for a cycle test.
    queue = [(a, {a}, set())]
    while queue:
        v, vertices, labels = queue.pop()
        if v == b:
            return vertices, labels
        for w, e in adj[v]:
            if w not in vertices:
                queue.append((w, vertices | {w}, labels | {e}))
    return None


def forest(edges, less, rng):
    """Edges map unique labels to distinct endpoints."""
    fixed = set()
    for _ in range(2):
        if not edges:
            return fixed
        best = {}
        for e, ends in edges.items():
            for v in ends:
                if v not in best or less(e, best[v]):
                    best[v] = e
        chosen = set(best.values())
        fixed.update(chosen)
        adj = adjacency(edges, chosen)
        root = {}
        for a in adj:
            if a not in root:
                stack = [a]
                while stack:
                    v = stack.pop()
                    root[v] = a
                    stack.extend(w for w, _ in adj[v] if w not in root)
        edges = {e: (root[a], root[b]) for e, (a, b) in edges.items()
                 if root[a] != root[b]}
    if not edges:
        return fixed

    sample = {e: ends for e, ends in edges.items() if rng.getrandbits(1)}
    F = forest(sample, less, rng)
    adj = adjacency(edges, F)
    kept = {}
    for e, ends in edges.items():
        route = path(adj, *ends)
        if route is None or e in F or any(less(e, y) for y in route[1]):
            kept[e] = ends
    return fixed | forest(kept, less, rng)


def solve(rank, B, supports, less, rng):
    """Return the minimum basis on B and the keys of supports.

    B must be a basis. Each outsider x must be spanned by the cheaper
    rows of B and at most two rows named in supports[x]. The listed rows
    may be redundant. less(a,b) is the strict weight comparator.
    """
    B = set(B)
    assert not B.intersection(supports) and rank(B) == len(B)
    root = object()
    edges = {b: (b, root) for b in B}
    for x, hint in supports.items():
        assert len(hint) <= 2 and set(hint) <= B
        active = [b for b in set(hint)
                  if rank((B - {b}) | {x}) == len(B) and less(x, b)]
        if len(active) == 2:
            edges[x] = tuple(active)
        elif active:
            edges[x] = (active[0], root)

    F = forest(edges, less, rng)
    adj = adjacency(edges, F)
    second = {e: edges[e] for e in F}
    for e in edges.keys() - F:
        a, b = edges[e]
        vertices, labels = path(adj, a, b)
        if root not in vertices and rank((B - vertices) | labels | {e}) == len(B):
            second[e] = (a, root)
    return forest(second, less, rng)


if __name__ == '__main__':
    from itertools import permutations
    from random import Random
    from check_batch_repair import scan, vamos
    from check_circuit_birth import binary

    rng = Random(231)

    def check(rank, B, supports, order):
        key = {x: i for i, x in enumerate(order)}
        answer = solve(rank, B, supports, lambda x, y: key[x] < key[y], rng)
        assert answer == scan(rank, set(), order), (B, supports, order, answer)

    # Every pair is independent. The parallel graph edges 2,3 must
    # both win when they are cheapest, testing the second forest.
    for order in permutations(range(4)):
        check(lambda s: min(2, len(s)), {0, 1}, {2: {0, 1}, 3: {0, 1}}, order)

    # All applicable orders for one basis of the Vamos matroid.
    B = {0, 1, 2, 4}
    assert vamos(B) == 4
    partners = {x: {b for b in B if vamos(B - {b} | {x}) == len(B)}
                for x in set(range(8)) - B}
    count = 0
    for order in permutations(range(8)):
        rows = {x: {b for b in bs if order.index(x) < order.index(b)}
                for x, bs in partners.items()}
        if all(len(a) <= 2 for a in rows.values()):
            check(vamos, B, rows, order)
            count += 1

    # Binary columns may have arbitrary cheap entries and redundant hints.
    for _ in range(500):
        r = rng.randrange(1, 35)
        n = rng.randrange(r, 3*r+1)
        B = set(range(r))
        order = rng.sample(range(n), n)
        cols = [1 << b for b in range(r)]
        rows = {}
        for x in range(r, n):
            rows[x] = set(rng.sample(range(r), min(2, r)))
            cols.append(sum(1 << b for b in B if
                            (b in rows[x] or order.index(b) < order.index(x))
                            and rng.randrange(2)))
        check(binary(cols), B, rows, order)
    print(f'Passed 24 uniform, {count} Vamos and 500 binary cases.')
