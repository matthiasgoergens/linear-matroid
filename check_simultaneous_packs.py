"""Audit two-sided pack certificates. Only the proof replay sees the hidden graph."""

from collections import Counter, defaultdict
from itertools import combinations, permutations
from random import Random


def layout(n, rng):
    # Number edges by their child. Cut heights give nested partitions,
    # including blocks which need not be subtrees.
    paths = [[x] for x in range(n)]
    groups = [[x] for x in range(n)]
    for node in range(n, 2*n-2):
        group = groups.pop(rng.randrange(len(groups)))
        group += groups.pop(rng.randrange(len(groups)))
        groups.append(group)
        for x in group:
            paths[x].append(node)
    height = [rng.randrange(5) for _ in range(2*n-2)]
    stages = []
    for j in range(1, 5):
        sides = [tuple(i for i in path if height[i] >= j) for path in paths]
        if any(sides):
            stages.append(sides)
    return stages + [[()] * n]


def prepare(order, stages):
    n = len(order)
    rank = {x: i for i, x in enumerate(order)}
    reach = [1 << x for x in range(n)]
    packs = [[(x, (x,)) for x in order] for _ in range(2)]
    trace = []
    for j, sides in enumerate(stages, 1):
        keys = defaultdict(set)
        for family in packs:
            for key, members in family:
                assert all(sides[x] == sides[key] for x in members)
                keys[sides[key]].add(key)
        for block in keys.values():
            chain = sorted(block, key=rank.get)
            for x, y in zip(chain, chain[1:]):
                reach[x] |= 1 << y
        # Store only consecutive sorted comparisons, then close transitively.
        for x in reversed(order):
            for y in order[rank[x]+1:]:
                if reach[x] >> y & 1:
                    reach[x] |= reach[y]
        new = []
        for reverse, family in enumerate(packs):
            blocks = defaultdict(list)
            for key, members in family:
                blocks[sides[key]].append((key, members))
            merged = []
            for block in blocks.values():
                block.sort(key=lambda p: rank[p[0]], reverse=bool(reverse))
                for i in range(0, len(block), 2):
                    key = block[min(i+1, len(block)-1)][0]
                    members = sum((p[1] for p in block[i:i+2]), ())
                    assert len(members) <= 2**j
                    for x in members:
                        a, b = (key, x) if reverse else (x, key)
                        assert reach[a] >> b & 1
                    merged.append((key, members))
            new.append(merged)
        trace.append((sides, reach[:], new))
        packs = new
    return rank, trace


def audit(rank, trace, graph, counts):
    upper, lower = dict(rank), dict(rank)
    live = set(rank)
    for sides, reach, families in trace:
        for x, y in graph:
            if x in live and y in live and sides[x] == sides[y]:
                assert reach[x] >> y & 1
        for reverse, family in enumerate(families):
            # First advance upper representatives, then lower representatives.
            waiting = defaultdict(list)
            for x, y in graph:
                if x in live and y in live and sides[x] != sides[y]:
                    assert upper[x] < lower[y]
                    waiting[y if reverse else x].append((x, y))
            old = (lower if reverse else upper).copy()
            witnesses = defaultdict(list)
            drop = set()
            for key, members in family:
                for a in members:
                    (lower if reverse else upper)[a] = rank[key]
                bad = [(x, y) for a in members for x, y in waiting[a]
                       if upper[x] >= lower[y]]
                if not bad:
                    continue
                x, y = bad[0]
                a, b = (y, x) if reverse else (x, y)
                cut = next((i for i in sides[a] if i not in sides[b]), None)
                # After the path up to the LCA, traverse the other arm down.
                if cut is None:
                    cut = next(i for i in reversed(sides[b]) if i not in sides[a])
                assert (cut in sides[a]) != (cut in sides[b])
                rows = witnesses[cut, cut in sides[a]]
                for u, v in rows:
                    assert sides[v if reverse else u] == sides[a]
                    if reverse:
                        assert old[y] < lower[v] <= upper[u] and (u, y) not in graph
                    else:
                        assert old[x] > upper[u] >= lower[v] and (x, v) not in graph
                rows.append((x, y))
                drop.update(members)
                counts['lower' if reverse else 'upper'] += 1
            live -= drop
            counts['multiple'] += sum(len(v) > 1 for v in witnesses.values())
        for x, y in graph:
            if x in live and y in live:
                assert (reach[x] >> y & 1) if sides[x] == sides[y] else upper[x] < lower[y]
    for x, y in graph:
        if x in live and y in live:
            assert reach[x] >> y & 1
            counts['certified'] += 1
    counts['graphs'] += 1


if __name__ == '__main__':
    rng = Random(50313)
    counts = Counter()
    for order in permutations(range(4)):
        rank, trace = prepare(order, [[(4,), (4,), (), ()], [()] * 4])
        edges = list(combinations(order, 2))
        for mask in range(1 << len(edges)):
            audit(rank, trace, {e for i, e in enumerate(edges) if mask >> i & 1}, counts)
    for _ in range(400):
        n = rng.randint(5, 40)
        order = rng.sample(range(n), n)
        rank, trace = prepare(order, layout(n, rng))
        for p in (0.04, 0.2, 0.8):
            graph = {e for e in combinations(order, 2) if rng.random() < p}
            audit(rank, trace, graph, counts)
    assert all(counts[k] for k in ('lower', 'upper', 'multiple', 'certified'))
    print(dict(counts))
