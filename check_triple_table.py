"""Check three-row unions against direct greedy on rank-oracle matroids.

Use the actual splitting-table implementation with batch extrema oracles.
Tests include equal rows, absent nominees, and all bases of the Vámos matroid.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from random import Random

from check_boundary import greedy
from table_route import build, components


def splitters(stored, queries, order, rng):
    """First differences in a tree and to a closest stored row per query.

    A public first column -1 isolates unrelated groups. Distance None denotes
    identical rows, so is later than all real distances.
    """
    if not stored:
        assert not queries
        return set()
    cols = [-1, *order]
    pos = {c: i for i, c in enumerate(cols)}
    pos[None] = len(cols)
    rows = stored + queries

    def least(batch):
        return [min(s, key=pos.get) for s in batch]

    def greatest(batch):
        return [max(s, key=pos.get) for s in batch]

    def distance(i, j):
        return next((x for x in cols if rows[i][x] != rows[j][x]), None)

    ids = range(len(stored))
    distinct = {tuple(rows[i][x] for x in cols): i for i in ids}
    edges, search = build(rows, list(distinct.values()), set(cols), least, greatest, rng)
    got = {x for i, j, x in edges}
    expected = {distance(i, j) for i, j in combinations(ids, 2)}
    for i, j in search(range(len(stored), len(rows))).items():
        d = distance(i, j)
        assert d != -1
        got.add(d)
        for k in ids:
            e = distance(i, k)
            assert pos[d] >= pos[e]
            if e != d:
                assert e == distance(j, k)
            expected.add(e)
    assert got - {None} == expected - {None}
    return got - {None, -1}


def marked_cells(group, w, groups, order, full):
    """Oracle version of the relevant tree nodes. Also check tree extraction."""
    pos = {x: i for i, x in enumerate(order)}
    pos[None] = len(order)
    edges = []
    for i, j in combinations(group, 2):
        d = next((x for x in order if full([i, j], w, x)), None)
        edges.append((i, j, d))

    def merge(parts, i, j):
        if parts[i] == parts[j]:
            return False
        old = parts[j]
        for k in parts:
            if parts[k] == old:
                parts[k] = parts[i]
        return True

    # A reference maximum spanning tree, including infinity edges.
    parts = {i: i for i in group}
    tree = [e for e in sorted(edges, key=lambda e: -pos[e[2]])
            if merge(parts, *e[:2])]
    for z in set(d for _, _, d in tree) - {None}:
        marked = {i for a, b, d in tree if d == z for i in (a, b)}
        parts = {i: i for i in group}
        for a, b, labels in components(tree, marked, z):
            if min(labels, key=pos.get) == z:
                merge(parts, a, b)
        for root in {parts[i] for i in marked}:
            ties = [(i, j) for i, j, d in tree if d == z and parts[i] == root]
            if len(ties) == 1 and z not in groups:
                continue
            S = {ties[0][0]}
            while True:
                old = len(S)
                for i, j, d in tree:
                    if pos[d] >= pos[z] and (i in S or j in S):
                        S.update((i, j))
                if old == len(S):
                    break
            children = {i: i for i in S}
            for i, j, d in tree:
                if i in S and j in S and d != z:
                    merge(children, i, j)
            assert len(set(children.values())) == len(ties) + 1
            for i, j, d in edges:
                if i in S and j in S:
                    assert (d == z) == (children[i] != children[j])
            yield z, children


def check(rank, basis, order, rng, count):
    B = frozenset(basis)
    r = len(B)
    assert rank(B) == r and rank(B.union(order)) == r
    assert B.isdisjoint(order)

    def reference(J):
        base = B.difference(J)
        picked = []
        for x in order:
            if rank(base | {x}) > len(base):
                picked.append(x)
                base |= {x}
        return picked

    def full(J, *labels):
        return rank(B.difference(J).union(labels)) == r

    # Singles and all pairs within the same nominee group.
    groups = defaultdict(list)
    for i in B:
        w = next((x for x in order if full([i], x)), None)
        if w is not None:
            groups[w].append(i)
    got = set(groups)
    mixed = defaultdict(list)
    same = defaultdict(list)
    for w, group in groups.items():
        for i, j in combinations(group, 2):
            z = next((x for x in order if full([i, j], w, x)), None)
            if z is not None:
                got.add(z)
        for z, children in marked_cells(group, w, groups, order, full):
            large = {c for c, _ in Counter(children.values()).most_common(2)}
            for i, c in children.items():
                if c not in large:
                    same[w, i, z].extend(j for j in children if children[j] != c)
            pairs = [(i, j) for i, j in combinations(children, 2)
                     if children[i] != children[j]]
            if z in groups:
                if len(pairs) <= len(children)*len(groups[z]):
                    mixed[z].extend((w, i, j) for i, j in pairs)
                else:
                    count['reverse pivots'] += len(groups[z])
                    for k in groups[z]:
                        # After fixing k and contracting z, every row in
                        # this node nominates w. Third labels split rows.
                        same[z, k, w, tuple(sorted(children))] = list(children)
    # In M/w with basis B-i, use the two-row table on j,k.
    mono = []
    for key, cell in same.items():
        w, i, z = key[:3]
        if len(cell) < 2:
            continue
        count['same pivots'] += 1
        for j in cell:
            row = {-1: key}
            for x in order:
                row[x] = frozenset(k for k in cell if k == j or
                                   not full([i, j, k], w, z, x))
            mono.append(row)
    got |= splitters(mono, [], order, rng)

    # Store singleton rows and query them with pairs.
    queries, stored = [], []
    for z, pairs in mixed.items():
        cell = frozenset(groups[z])
        symbols = {}
        for k in cell:
            row = {-1: z}
            for x in order:
                row[x] = frozenset(l for l in cell if l == k or
                                   not full([k, l], z, x))
            stored.append(row)
            symbols[k] = row
        for w, i, j in pairs:
            row = {-1: z}
            for x in order:
                bad = frozenset(k for k in cell if not full([i, j, k], w, z, x))
                # Empty set is the sentinel. Every other value is exactly
                # one whole class, including the universal class at w and z.
                if x in (w, z):
                    assert bad == cell
                for k in cell:
                    assert (symbols[k][x] == bad) == (k in bad)
                count['empty' if not bad else 'whole' if bad == cell else 'proper'] += 1
                row[x] = bad
            queries.append(row)
            for k in cell:
                third = next((x for x in order if row[x] != symbols[k][x]), None)
                assert reference([i, j, k]) == [w, z] + ([] if third is None else [third])
                count['mixed triples'] += 1
    got |= splitters(stored, queries, order, rng)
    expected = set()
    for size in (1, 2, 3):
        for J in combinations(B, size):
            expected.update(reference(J))
            count['projections'] += 1
        if size == 2:
            count['additional winners'] += len(got - expected)
    assert got == expected, (B, order, got, expected)
    count['instances'] += 1


def main():
    rng = Random(352049)
    count = Counter()
    pairs = [frozenset((2*i, 2*i+1)) for i in range(4)]
    holes = {a | b for a, b in combinations(pairs, 2)} - {pairs[2] | pairs[3]}

    def vamos(S):
        return min(4, len(S)) - (S in holes)

    for B in combinations(range(8), 4):
        if vamos(frozenset(B)) == 4:
            for order in permutations(set(range(8)) - set(B)):
                check(vamos, B, order, rng, count)
    print('Vámos:', dict(count))
    count.clear()

    for _ in range(1800):
        r = rng.randint(3, 10)
        m = rng.randint(1, 2*r)
        cols = [1 << i for i in range(r)] + [rng.randrange(1 << r) for _ in range(m)]

        @lru_cache(None)
        def binary(S):
            return len(greedy(cols, (), S))

        check(binary, range(r), rng.sample(range(r, r+m), m), rng, count)
    print('Binary:', dict(count))
    assert count['proper'] and count['additional winners']


if __name__ == '__main__':
    main()
