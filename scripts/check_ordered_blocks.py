"""Audit ordered blocks extracted from a lower-graph cover."""
from functools import lru_cache
from itertools import permutations, groupby
from random import Random


@lru_cache(maxsize=4096)
def matching(edges):
    if not edges:
        return ()
    (r, c), *tail = edges
    keep = ((r, c),) + matching(tuple((u, v) for u, v in tail if u != r and v != c))
    return max(keep, matching(tuple(tail)), key=len)


def extract(edges, candidates, bucket, s):
    M = matching(tuple(sorted(candidates)))
    assert len({x for e in M for x in e}) == 2*len(M)
    ordered = sorted(M, key=lambda e: bucket[e[1]])
    for _, group in groupby(ordered, key=lambda e: bucket[e[1]]):
        assert len(list(group)) <= s
    for (r, c) in ordered:
        assert all((r, y) not in edges for _, y in M if bucket[y] < bucket[c])
    groups = wide = 0
    for h in range(1, len(M) + 1):
        t = len(M) // (h + s - 1)
        earlier = set()
        for i in range(t):
            start = i * (h + s - 1)
            group = ordered[start:start+h]
            assert len(group) == h
            assert not any((r, c) in edges for r, _ in group for c in earlier)
            earlier.update(c for _, c in group)
        groups += t >= 2
        wide += t >= 2 and h >= 2
    return groups, wide


def audit(edges, order, S, cuts, s):
    bucket = {}
    for i, x in enumerate(order):
        bucket[x] = sum(j <= i for j in cuts)
    assert all(sum(bucket[x] == b for x in S) <= s for b in set(bucket.values()))
    # Probe the far end of every possible first bucket, directly.
    # The weighted scan may skip a forecast, then its target is removed.
    active = {(r, c) for r, c in edges if order.index(c) < order.index(r)}
    assert all(r in S or c in S for r, c in active)
    count = nontrivial = wide = 0
    for reverse in (False, True):
        graph = {(c, r) if reverse else (r, c) for r, c in edges}
        bins = {x: (-bucket[x] if reverse else bucket[x]) for x in S}
        rank = {x: (-i if reverse else i) for i, x in enumerate(order)}
        for mask in range(1 << len(S)):
            free = S - subset(sorted(S), mask)
            candidates = set()
            for r in {x for x, y in graph}:
                available = [y for y in free if (r, y) in graph]
                if not available:
                    continue
                first = min(bins[y] for y in available)
                last = max(rank[y] for y in S if bins[y] == first)
                if last < rank[r]:
                    # A confirmed hit forces this target into the cover.
                    assert any(rank[y] < rank[r] for y in available)
                    continue
                for y in available:
                    if bins[y] > first:
                        assert rank[y] > rank[r]
                    else:
                        candidates.add((r, y))
            g, w = extract(graph, candidates, bins, s)
            count += 1
            nontrivial += g
            wide += w
    return count, nontrivial, wide


def subset(xs, bits):
    return {x for i, x in enumerate(xs) if bits >> i & 1}


if __name__ == '__main__':
    results = []
    proposals = [(r, c) for r in range(2) for c in range(2, 4)]
    for order in permutations(range(4)):
        for i in range(16):
            edges = subset(proposals, i)
            for j in range(16):
                S = subset(order, j)
                if any(order.index(c) < order.index(r) and not S.intersection((r, c))
                       for r, c in edges):
                    continue
                for k in range(8):
                    cuts = subset(range(1, 4), k)
                    # The smallest valid s implies the claim for larger s.
                    points = [0, *sorted(cuts), 4]
                    s = max(1, *(len(S.intersection(order[a:b]))
                                 for a, b in zip(points, points[1:])))
                    results.append(audit(edges, order, S, cuts, s))
    rng = Random(2707)
    for _ in range(80):
        order = rng.sample(range(10), 10)
        S = subset(order, rng.randrange(1024))
        edges = {(r, c) for r in range(5) for c in range(5, 10)
                 if (order.index(r) < order.index(c) or r in S or c in S)
                 and rng.randrange(2)}
        s = rng.randint(1, 3)
        cuts = [order.index(x) for x in sorted(S, key=order.index)[s::s]]
        results.append(audit(edges, order, S, cuts, s))
    # Later columns can see all earlier rows. Four diagonal pairs survive.
    planted = audit({(r, 4+c) for r in range(4) for c in range(r, 4)},
                    (0, 4, 1, 5, 2, 6, 3, 7), set(range(4)), {2, 4, 6}, 1)
    assert planted[2]  # At the empty cover h=t=2 works.
    results.append(planted)
    masks, groups, wide = map(sum, zip(*results))
    print(f"{len(results)} instances, {masks} masks, {groups} multi-group tests ({wide} wide) passed.")
