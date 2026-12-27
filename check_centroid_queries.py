"""Check binary three-row projection unions via centroid queries.

Rows are bit masks. Only the batch oracles see column priorities.
The independent reference enumerates triples of original row indices.
"""
from collections import defaultdict
from itertools import combinations, permutations
from random import Random

from table_route import build


def centroid_pairs(tree, ids):
    adj = {v: set() for v in ids}
    for a, b, _ in tree:
        adj[a].add(b)
        adj[b].add(a)

    def visit(root):
        # Work in the component left by earlier centroid cuts.
        order = [root]
        parent = {root: None}
        for a in order:
            for b in adj[a]:
                if b != parent[a]:
                    parent[b] = a
                    order.append(b)
        size = {}
        for a in reversed(order):
            size[a] = 1 + sum(size[b] for b in adj[a] if b != parent[a])
        c = next(a for a in reversed(order) if 2*size[a] > len(order))
        for a in order:
            if a != c:
                yield a, c
        for b in adj[c]:
            adj[b].remove(c)
            yield from visit(b)

    return list(visit(ids[0]))


def union(masks, columns, least, greatest, rng):
    ids = sorted(set(masks) | {0})

    def bits(v):
        return tuple((v >> c) & 1 for c in range(columns))

    def support(v):
        return {c for c in range(columns) if v >> c & 1}

    rows = {v: bits(v) for v in ids}
    tree, search = build(rows, ids, set(range(columns)), least, greatest, rng)
    out = {z for _, _, z in tree}
    old = len(out)
    groups = defaultdict(list)
    live = ids[1:]
    for k, z in zip(live, least([support(k) for k in live]), strict=True):
        groups[z].append(k)

    # Each group is already connected, since its rows agree through
    # their first one. Ignore centroid separators between groups.
    owner = {i: z for z, cell in groups.items() for i in cell}
    forest = defaultdict(list)
    for a, b, date in tree:
        if owner.get(a) == owner.get(b):
            forest[owner[a]].append((a, b, date))
    pairs = []
    for w, cell in groups.items():
        assert len(forest[w]) == len(cell) - 1
        pairs.extend(centroid_pairs(forest[w], cell))
    assert len(pairs) <= len(ids)*(len(ids).bit_length() - 1)
    dates = least([support(i ^ c) for i, c in pairs])
    queries = {i ^ k for (i, _), z in zip(pairs, dates, strict=True) for k in groups[z]}
    queries.difference_update(ids)  # Identical stored row gives only old dates.
    rows.update((v, bits(v)) for v in queries)
    answers = search(queries)
    assert answers.keys() == queries
    out.update(least([support(v ^ a) for v, a in answers.items()]))
    return out, old, len(pairs), len(queries)


def check(masks, order, rng):
    pos = {c: j for j, c in enumerate(order)}

    def least(sets):
        return [min(s, key=pos.get) for s in sets]

    def greatest(sets):
        return [max(s, key=pos.get) for s in sets]

    got, old, pairs, queries = union(masks, len(order), least, greatest, rng)
    expected = set()
    for t in (1, 2, 3):
        for items in combinations(masks, t):
            v = 0
            for row in items:
                v ^= row
            if v:
                expected.add(next(c for c in order if v >> c & 1))
    assert got == expected, (masks, order, got, expected)
    return len(got) - old, pairs, queries


def balanced(n):
    # n leaves. Each internal node labels its right child and also
    # has a singleton-nomination row with a private late bit.
    assert n >= 2 and n & (n - 1) == 0
    rows = []
    for i in range(n, 2*n):
        v = 1
        while i > 1:
            if i % 2:
                v |= 1 << (i // 2)
            i //= 2
        rows.append(v)
    rows.extend((1 << i) | (1 << (n+i-1)) for i in range(1, n))
    return rows, range(2*n-1)


if __name__ == '__main__':
    rng = Random(803587)
    for mask in range(256):
        rows = [i for i in range(8) if mask >> i & 1]
        for order in permutations(range(3)):
            check(rows, order, rng)
    extra = 0
    for _ in range(1000):
        m = rng.randrange(1, 23)
        rows = [rng.getrandbits(m) for _ in range(rng.randrange(1, 32))]
        extra += check(rows + [rows[0], 0], rng.sample(range(m), m), rng)[0]
    print('1536 cube orders and 1000 random instances passed, random extra dates:', extra)
    for n in (2, 4, 8, 16, 32, 64):
        extra, pairs, queries = check(*balanced(n), rng)
        assert extra == n-1
        print(f'{n} leaves: {extra} extra dates, {pairs} centroid pairs, {queries} queries')
