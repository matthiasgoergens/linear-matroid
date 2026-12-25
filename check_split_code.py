"""Base-four rank embedding and split code for the exchange forest."""
from bisect import bisect_right
from collections import Counter
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_contact_forest import degree, degree_table, forest
from check_hidden_packets import components, exchanges


def parts(ids, edges):
    groups = {i: frozenset({i}) for i in ids}
    for x, y in edges:
        joined = groups[x] | groups[y]
        for i in joined:
            groups[i] = joined
    return set(groups.values())


def decode(n, height, limit, splits, roots):
    """Recover the recursive calls with no anchor positions or rank queries."""
    bits = iter(roots)
    adj = [[] for _ in range(n)]
    for (x, y), depth in splits.items():
        adj[x].append((y, depth))
        adj[y].append((x, depth))
    out = []

    def visit(ids, m):
        edges = (e for e, depth in splits.items()
                 if depth >= m and e[0] in ids and e[1] in ids)
        for comp in sorted(parts(ids, edges), key=min):
            if m == height or len(comp) <= limit:
                out.append((m, comp, None))
                continue
            root = min(comp)
            child = {root: next(bits)}
            stack = [root]
            while stack:
                x = stack.pop()
                for y, depth in adj[x]:
                    if depth < m or y in child:
                        continue
                    assert y in comp
                    child[y] = child[x] ^ (depth == m)
                    stack.append(y)
            assert child.keys() == comp
            left = frozenset(x for x in child if not child[x])
            out.append((m, comp, left))
            visit(left, m+1)
            visit(comp-left, m+1)

    visit(frozenset(range(n)), 0)
    assert next(bits, None) is None
    return out


def trial(rank, order, anchors, height, limit, stats):
    n = len(order)
    pos = {x: i for i, x in enumerate(order)}
    ids = frozenset(order)
    anchor_ranks = sorted(pos[x] for x in anchors)
    cell = [bisect_right(anchor_ranks, pos[x]) for x in range(n)]
    assert max(cell) < 1 << height
    q = [pos[x]+n*int(format(cell[x], 'b'), 4) for x in range(n)]
    assert sorted(ids, key=q.__getitem__) == order
    optimum = frozenset(scan(rank, set(), order))
    edges = tuple(sorted(exchanges(rank, ids, optimum)))
    # A split at depth d means agreement on d bits, followed by disagreement.
    depth = {(x, y): height-(cell[x] ^ cell[y]).bit_length() for x, y in edges}
    gap = {(x, y): q[y]-q[x] for x, y in edges}
    assert all(g > 0 for g in gap.values())
    ordered = sorted(edges, key=lambda e: (gap[e], e))
    assert all(depth[a] >= depth[b] for a, b in zip(ordered, ordered[1:]))
    tree = forest(n, ordered)
    if n <= 8:
        first, _ = degree_table(n, edges)
        assert first[degree(n, tree)] == tree
        stats['degree decodes'] += 1
    splits = {e: depth[e] for e in tree}
    stats['same cell edges'] += sum(d == height for d in splits.values())
    for m in range(height+1):
        kept = [e for e in tree if splits[e] >= m]
        internal = [(x, y) for x, y in edges
                    if cell[x] >> (height-m) == cell[y] >> (height-m)]
        assert parts(ids, kept) == parts(ids, internal)
        stats['levels'] += 1

    # Independent reference: recompute components from each minor's rank.
    roots = []
    calls = []

    def visit(active, contracted, m):
        base_rank = rank(contracted)

        def minor(s):
            return rank(contracted | s) - base_rank

        for comp in sorted(components(minor, active), key=min):
            if m == height or len(comp) <= limit:
                calls.append((m, comp, None))
                continue
            shift = height-1-m
            left = frozenset(x for x in comp if not (cell[x] >> shift) & 1)
            roots.append(int(min(comp) not in left))
            calls.append((m, comp, left))
            stats['bit requests'] += len(comp)
            visit(left, contracted, m+1)
            visit(comp-left, contracted | left, m+1)

    visit(ids, frozenset(), 0)
    assert decode(n, height, limit, splits, roots) == calls
    stats['root bits'] += len(roots)
    stats['trials'] += 1


if __name__ == '__main__':
    rng = Random(30701)
    stats = Counter()
    for n, repetitions in [(8, 500), (24, 400)]:
        for _ in range(repetitions):
            order = rng.sample(range(n), n)
            height = rng.randrange(1, 8)
            anchors = rng.choices(order, k=rng.choice([(1 << height)-1,
                                                        rng.randrange(1 << height)]))
            limit = rng.choice([height, 1, 2, 3])
            if n == 8:
                trial(vamos, order, anchors, height, limit, stats)
            cols = rng.choices(range(1 << (n//2)), k=n)
            trial(lambda s: len(greedy(cols, (), s)), order, anchors, height, limit, stats)
    assert 0 < stats['root bits'] < stats['bit requests']
    assert stats['same cell edges']
    print(dict(stats))
