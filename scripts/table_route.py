"""Splitter algorithm with shared columns. least/greatest are batch oracles.
All row IDs and column IDs are integers. Symbols must be hashable.
The prototype favours literal set construction over RAM efficiency.
"""
from itertools import combinations


def components(edges, marked, threshold):
    """Steiner tree compressed to paths. Each path asks one batch query."""
    tree = {}
    for a, b, c in edges:
        tree.setdefault(a, {})[b] = {c}
        tree.setdefault(b, {})[a] = {c}
    for x in list(tree):
        # A single pass can leave redundant branches. Prune leaves first.
        while x in tree and x not in marked and len(tree[x]) == 1:
            y = next(iter(tree[x]))
            del tree[y][x]
            del tree[x]
            x = y
    for x in list(tree):
        if x not in marked:
            if len(tree[x]) == 2:
                (a, left), (b, right) = tree.pop(x).items()
                del tree[a][x], tree[b][x]
                tree[a][b] = tree[b][a] = left | right
    return [(x, y, path | {threshold}) for x in tree
            for y, path in tree[x].items() if x < y]


def group(rows, edges, entries, least):
    """Group (row, anchor, departure) by agreement through departure."""
    buckets = {}
    for x, a, i in entries:
        buckets.setdefault((i, rows[x][i]), []).append((x, a))
    parents = {}

    def find(k):
        while k in parents:
            k = parents[k]
        return k

    jobs = [(key, a, b, query) for key, pairs in buckets.items()
            for a, b, query in components(edges, {v for _, v in pairs}, key[0])]
    for (key, a, b, _), c in zip(jobs, least([j[-1] for j in jobs]), strict=True):
        if c == key[0]:
            u, v = find((key, a)), find((key, b))
            if u != v:
                parents[u] = v
    groups = {}
    for key, pairs in buckets.items():
        for x, a in pairs:
            groups.setdefault(find((key, a)), []).append(x)
    return list(groups.values())


def build(rows, ids, columns, least, greatest, rng, divisor=16):
    """Build on r distinct rows and m columns in O(m log(2+r/m)) expected
    comparisons with shared extrema. Return a tree and a batch nearest search.
    """
    if len(ids) > 1 and len(ids) > len(columns):
        # One tall layer only. Use the original linear builder on a square
        # sample and share all pair requests across the remaining children.
        sample = rng.sample(ids, len(columns))
        tree, search = _build(rows, sample, columns, least, greatest, rng, divisor)
        return _extend(rows, ids, columns, sample, tree, search, least)
    return _build(rows, ids, columns, least, greatest, rng, divisor)


def _build(rows, ids, columns, least, greatest, rng, divisor):
    """Original O(rows + columns) builder with recursive column filtering."""
    if len(ids) == 1:
        return [], lambda queries: {x: ids[0] for x in queries}

    sample = rng.sample(ids, max(1, len(ids)//divisor))
    partial = {c for c in columns if rng.randrange(2)}
    unique, duplicates = {}, []
    for x in sample:
        a = unique.setdefault(tuple(rows[x][c] for c in partial), x)
        if a != x:
            duplicates.append((x, a))
    provisional, _ = _build(rows, list(unique.values()), partial, least, greatest, rng, divisor)
    keep = {c for _, _, c in provisional}
    for a, b in duplicates:
        keep.update(c for c in columns if rows[a][c] != rows[b][c])
    tests = {}
    for c in set(columns) - keep:
        labels = {d for a, b, d in provisional if rows[a][c] != rows[b][c]}
        if labels:
            tests[c] = labels | {c}
    for c, last in zip(tests, greatest(list(tests.values())), strict=True):
        if c != last:
            keep.add(c)

    tree, search = _build(rows, sample, keep, least, greatest, rng, divisor)
    return _extend(rows, ids, columns, sample, tree, search, least)


def _extend(rows, ids, columns, sample, tree, search, least):
    def diff(x, y, domain):
        return {c for c in domain if rows[x][c] != rows[y][c]}

    rest = set(ids) - set(sample)
    anchors = search(rest)
    dep = dict(zip(rest, least([diff(x, anchors[x], columns) for x in rest]), strict=True))
    entries = [(x, anchors[x], dep[x]) for x in rest]
    children = group(rows, tree, entries, least)
    pairs = [p for child in children for p in combinations(child, 2)]
    labels = dict(zip(pairs, least([diff(a, b, columns) for a, b in pairs]), strict=True))
    labels.update({(b, a): c for (a, b), c in list(labels.items())})

    # Learn all directions within each child's set of distinct splitters.
    chunks = [{labels[a, b] for a, b in combinations(child, 2)} for child in children]
    checks = [set(p) for chunk in chunks for p in combinations(chunk, 2)]
    earlier = {frozenset(q): c for q, c in zip(checks, least(checks), strict=True)}
    edges = tree.copy()
    for child, chunk in zip(children, chunks, strict=True):
        x = child[0]
        edges.append((x, anchors[x], dep[x]))
        scores = {c: sum(earlier[frozenset((c, d))] == d for d in chunk if d != c)
                  for c in chunk}
        parts = {v: v for v in child}
        for a, b in sorted(combinations(child, 2), key=lambda p: -scores[labels[p]]):
            if parts[a] != parts[b]:
                edges.append((a, b, labels[a, b]))
                old = parts[b]
                for v in child:
                    if parts[v] == old:
                        parts[v] = parts[a]

    def query(queries):
        ans = search(queries)
        # Queries may be arbitrary external rows. Tag them with fresh IDs
        # for grouping even when they already occur in this layer.
        external = {~x: x for x in queries}
        jobs = {tag: diff(x, ans[x], set(dep.values())) for tag, x in external.items()}
        live = [tag for tag in jobs if jobs[tag]]
        probes = [(tag, ans[external[tag]], c) for tag, c in
                  zip(live, least([jobs[t] for t in live]), strict=True)]
        view = {x: rows[x] for x in rest}
        view.update({tag: rows[x] for tag, x in external.items()})
        for bucket in group(view, tree, entries + probes, least):
            candidates = [x for x in bucket if x in rest]
            if not candidates:
                continue
            for tag in bucket:
                if tag in external:
                    x = external[tag]
                    a = candidates[0]
                    for b in candidates[1:]:
                        c = labels[a, b]
                        if rows[x][c] == rows[b][c]:
                            a = b
                    ans[x] = a
        return ans

    return edges, query


def projected_union(rank, basis, candidates, least, greatest, rng):
    """Union for all one- and two-row releases. Include basis in
    candidates to obtain certified global winners. No hidden order input.
    """
    basis = frozenset(basis)
    return projected_blocks(rank, basis, candidates, [basis], least, greatest, rng)[0]


def projected_blocks(rank, basis, candidates, blocks, least, greatest, rng):
    """One union per disjoint block, using a single shared splitter table.
    Only releases entirely inside one block contribute to its union.
    """
    basis, candidates = frozenset(basis), frozenset(candidates)
    seen, jobs = set(), []
    for block in blocks:
        block = list(block)
        for i in block:
            if i not in basis or i in seen:
                raise ValueError("blocks must be disjoint subsets of the basis")
            seen.add(i)
        jobs.append((rank, basis, candidates, block))
    return _projected_batch(jobs, least, greatest, rng)


def projected_batch(instances, least, greatest, rng):
    """One projection union per (rank, basis, candidates) on common keys."""
    jobs = []
    for rank, basis, candidates in instances:
        basis = frozenset(basis)
        jobs.append((rank, basis, frozenset(candidates), basis))
    return _projected_batch(jobs, least, greatest, rng)


def _projected_batch(jobs, least, greatest, rng):
    out = [set() for _ in jobs]
    choices = {}
    columns = set()
    for k, (rank, basis, candidates, block) in enumerate(jobs):
        columns.update(candidates)
        for i in block:
            choices[k, i] = {x for x in candidates
                             if rank((basis-{i}) | {x}) == len(basis)}
    active = [key for key in choices if choices[key]]
    groups = {}
    for (k, i), w in zip(active, least([choices[key] for key in active]), strict=True):
        groups.setdefault((k, w), []).append(i)
    tag = object()
    rows = []
    for (k, w), cell in groups.items():
        rank, basis, candidates, _ = jobs[k]
        out[k].add(w)
        for i in cell:
            row = {x: (frozenset(j for j in cell if j == i or
                                 rank((basis-{i, j}) | {w, x}) < len(basis))
                       if x in candidates else None)
                   for x in columns}
            row[tag] = (k, w)
            rows.append(row)
    if not rows:
        return out

    def tagged(batch):
        low = iter(least([s for s in batch if tag not in s]))
        return [tag if tag in s else next(low) for s in batch]

    def high(batch):
        top = iter(greatest([s-{tag} for s in batch if s-{tag}]))
        return [next(top) if s-{tag} else tag for s in batch]

    ids = list({tuple(row.values()): i for i, row in enumerate(rows)}.values())
    edges, _ = build(rows, ids, columns | {tag}, tagged, high, rng)
    for a, b, c in edges:
        # The artificial tag is strictly cheapest, so a real splitter
        # connects two rows from the same block with the same nominee.
        if c != tag:
            assert rows[a][tag] == rows[b][tag]
            out[rows[a][tag][0]].add(c)
    return out


def local_candidates(rank, ground, basis, train, core, blocks, order, least, greatest, rng):
    """Compress tests to minor restrictions. Core is the training answer.
    The only sort is on the core, once for all tests.
    """
    def residual(a):
        return rank(core | a) - len(core)

    blocks = list(blocks)
    local = projected_blocks(residual, basis-train, ground-core,
                             (t-train for t in blocks), least, greatest, rng)
    seq = order(core)
    out = []
    for t, nominees in zip(blocks, local, strict=True):
        fixed = basis - t
        kept = set()
        for x in seq:
            if rank(fixed | kept | {x}) > len(fixed) + len(kept):
                kept.add(x)
        out.append(kept | (nominees - fixed))
    return out
