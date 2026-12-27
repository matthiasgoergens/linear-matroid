"""Test trigger selection with sparse degrees, two counts and unordered roots."""
from collections import Counter, defaultdict
from itertools import combinations
from random import Random


def graph(edges):
    adj = defaultdict(set)
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    return adj


def grow(adj, seeds):
    seen, todo = set(seeds), list(seeds)
    while todo:
        for v in adj[todo.pop()] - seen:
            seen.add(v)
            todo.append(v)
    return seen


def skeleton(block, root, bad, edges, rng):
    # A spanning tree of the quotient, retaining the original winner IDs.
    good = graph((x, y) for x, y in edges if y not in bad)
    reached = {root}
    picked = set()
    while reached != block:
        x, y = rng.choice(sorted((x, y) for x, y in edges if y in bad
                                 and (x in reached) != (y in reached)))
        picked.add((x, y))
        reached |= grow(good, {x, y})
    # Only winner components can be non-bad leaves, as every bad node stays.
    group = {x: min(grow(good, {x})) for x, _ in picked}
    degree = Counter(group[x] for x, _ in picked)
    saved = {(x, y) for x, y in picked if degree[group[x]] > 1}
    assert len(saved) <= 2 * (len(block & bad) - 1)
    return saved


def decode(edges, degrees):
    # Realise the degrees from scratch by augmenting paths. An unused
    # edge can occur precisely when it lies on an alternating cycle.
    source, sink = -1, -2
    adj = defaultdict(set)
    cap = Counter()
    for x, y in edges:
        adj[x].add(y)
        cap[x, y] = 1
    for v, d in degrees.items():
        a, b = (source, v) if adj[v] else (v, sink)
        adj[a].add(b)
        cap[a, b] = d
    while adj[source]:
        parent = {source: None}
        todo = [source]
        while sink not in parent:
            a = todo.pop()
            for b in adj[a] - parent.keys():
                parent[b] = a
                todo.append(b)
        b = sink
        while b != source:
            a = parent[b]
            cap[a, b] -= 1
            if cap[a, b] == 0:
                adj[a].remove(b)
            adj[b].add(a)
            cap[b, a] += 1
            b = a
    union = {(x, y) for x, y in edges if x in grow(adj, {y})}
    assert all(degrees[v] for e in union for v in e)
    return union


def candidates(t, live, edges, bad, stamp, union, headers, counts):
    current = {(x, y) for x, y in edges if x in live and y in live}
    open_edges = {(x, y) for x, y in current if y not in bad and stamp[y] < t}
    links = graph(open_edges | (current & union))
    good = graph(open_edges)
    for root in live & headers.keys():
        b, w = headers[root]
        marked = grow(links, {root}) & bad
        if len(marked) != b:
            counts['bad rejected'] += 1
            continue
        winners = {x for x, y in current if y in marked}
        if len(winners) != w:
            counts['winner rejected'] += 1
            continue
        yield root, grow(good, marked | winners)


def trial(rng, counts):
    blocks, roots, bad, edges, saved, headers = {}, {}, set(), set(), set(), {}
    labels = list(range(50))
    rng.shuffle(labels)
    past = set()
    for i in range(1, rng.randint(3, 6)):
        xs = {labels.pop() for _ in range(rng.randint(1, 5))}
        ys = {labels.pop() for _ in range(rng.randint(1, 5))}
        block = blocks[i] = xs | ys
        root = roots[i] = rng.choice(sorted(ys))
        bad |= {root} | {y for y in ys if rng.random() < .45}
        p = rng.choice([.15, .5, .95])
        local = {(x, y) for x in xs for y in ys if rng.random() < p}
        while (seen := grow(graph(local), {root})) != block:
            local.add(rng.choice(sorted((x, y) for x in xs for y in ys
                                        if (x in seen) != (y in seen))))
        saved |= skeleton(block, root, bad, local, rng)
        headers[root] = len(ys & bad), len({x for x, y in local if y in bad})
        q = rng.choice([0, .1, .5])
        edges |= local | {(x, y) for x in past for y in ys if rng.random() < q}
        past |= xs
    index = {v: i for i, block in blocks.items() for v in block}
    stamp = {y: rng.randrange(max((index[x] for x, z in edges
                                   if y == z and index[x] < index[y]), default=0), index[y])
             for y in set(index) - past - bad}
    union = decode(edges, Counter(v for e in saved for v in e))
    assert saved <= union and all(index[x] == index[y] for x, y in union)
    counts['graphs with alternate realisations'] += saved != union
    live = set(index)
    for t, root in roots.items():
        possible = dict(candidates(t, live, edges, bad, stamp, union, headers, counts))
        assert possible[root] == blocks[t]
        counts['true candidates'] += 1
        counts['later candidates'] += len(possible) - 1
        assert all(a <= blocks[index[r]] for r, a in possible.items())
        for a, b in combinations(possible.values(), 2):
            assert a.isdisjoint(b)
            assert not any((x in a and y in b) or (x in b and y in a) for x, y in edges)
        live -= possible[root]


if __name__ == '__main__':
    rng, counts = Random(109938), Counter()
    for _ in range(5000):
        trial(rng, counts)
    assert len(counts) == 5 and min(counts.values()) > 0
    print('5000 graphs', dict(counts))
