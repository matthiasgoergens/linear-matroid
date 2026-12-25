"""Finite checks for an exchange forest and its projection to a hidden mask."""
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations
from math import isqrt
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_hidden_packets import components, exchanges


def forest(n, edges):
    parts = list(range(n))
    out = []
    for x, y in edges:
        a, b = parts[x], parts[y]
        if a != b:
            parts = [a if c == b else c for c in parts]
            out.append((x, y))
    return tuple(sorted(out))


def degree(n, edges):
    d = [0]*n
    for x, y in edges:
        d[x] += 1
        d[y] += 1
    return tuple(d)


@lru_cache(maxsize=128)
def degree_table(n, edges):
    # Unweighted decoder. All acyclic subsets of this size span.
    size = len(forest(n, edges))
    first, count = {}, Counter()
    for f in combinations(edges, size):
        if len(forest(n, f)) == size:
            d = degree(n, f)
            first.setdefault(d, f)
            count[d] += 1
    return first, count


def project(adj, tree, mask, packet, stats):
    # Distance is the sum of rank gaps along the unique path.
    sites = [[] for _ in adj]
    for t in mask:
        todo = [(t, None, 0)]
        while todo:
            x, prev, d = todo.pop()
            sites[x].append((d, t))
            todo.extend((y, x, d+w) for y, w in adj[x] if y != prev)
    owner = {x: min(opts)[1] for x, opts in enumerate(sites) if opts}
    cut = [(x, y) for x, y in tree if owner.get(x) != owner.get(y)]
    # Reconstruct ownership from the cut flags without distances.
    part = [{x} for x in range(len(adj))]
    for e in tree:
        if e not in cut:
            x, y = e
            merged = part[x] | part[y]
            for z in merged:
                part[z] = merged
    decoded = {}
    for x, group in enumerate(part):
        roots = group & mask
        assert len(roots) <= 1
        if roots:
            decoded[x], = roots
    assert decoded == owner
    contacts = set()
    for x, y in cut:
        u, v = decoded[x], decoded[y]
        if packet[u] != packet[v]:
            contacts.update(((u, v), (v, u)))
    stats['crossings'] += len(contacts)//2
    return owner, contacts


def packing(adj, mask, packet, owner, contacts, pos, stats):
    """Check every hop radius and gap cutoff, including unmasked vertices."""
    n = len(adj)
    sizes = Counter(packet.values())
    nearest = {p: float('inf') for p in sizes}
    for u, v in contacts:
        nearest[packet[u]] = min(nearest[packet[u]], abs(pos[u]-pos[v]))
    for limit in range(1, n):
        # Build the complete hop balls, so the check covers any choice of
        # r reachable vertices in each ball, not only the first r in BFS.
        hops = {}
        for x in mask:
            dist = {x: 0}
            todo = deque([x])
            while todo:
                a = todo.popleft()
                for b, gap in adj[a]:
                    if gap <= limit and b not in dist:
                        dist[b] = dist[a]+1
                        todo.append(b)
            hops[x] = dist
        for r in range(1, n+1):
            exceptional = set()
            covered = {}
            for x, dist in hops.items():
                p = packet[x]
                if len(dist) < r or nearest[p] <= 2*r*limit:
                    continue
                ball = {y for y in dist if dist[y] <= r}
                assert len(ball) >= r
                for y in ball:
                    # Along the path, the two owner distances at a transition
                    # are bounded by the respective distances back to x.
                    assert packet[owner[y]] == p
                    assert covered.setdefault(y, p) == p
                if sizes[p]**2 < r and nearest[p] > 4*r*limit:
                    exceptional.add(p)
            assert r*len(exceptional) <= r*len(set(covered.values())) <= len(covered) <= n
            stats['packing tests'] += 1
            stats['exceptional packets'] += len(exceptional)
            stats['multi-packet packings'] += len(exceptional) > 1


def trial(rank, order, rng, stats):
    n = len(order)
    pos = {x: j for j, x in enumerate(order)}
    ids = frozenset(order)
    optimum = frozenset(scan(rank, set(), order))
    edges = tuple(sorted(exchanges(rank, ids, optimum)))
    gaps = {(x, y): pos[y]-pos[x] for x, y in edges}
    assert all(d > 0 for d in gaps.values())
    tree = forest(n, sorted(edges, key=lambda e: (gaps[e], e)))
    d = degree(n, tree)
    assert sum(gaps[e] for e in tree) == sum(
        d[x]*pos[x]*(-1 if x in optimum else 1) for x in order)
    if n <= 8:
        first, count = degree_table(n, edges)
        assert first[d] == tree
        stats['degree checks'] += 1
        stats['noninjective tables'] += max(count.values()) > 1

    adj = [[] for _ in order]
    for x, y in tree:
        adj[x].append((y, gaps[x, y]))
        adj[y].append((x, gaps[x, y]))
    mask = set(rng.sample(order, rng.randrange(n+1)))
    colors = rng.randrange(1, n+1)
    packet = {x: rng.randrange(colors) for x in mask}
    owner, contacts = project(adj, tree, mask, packet, stats)
    packing(adj, mask, packet, owner, contacts, pos, stats)
    intervals = list(combinations(range(n+1), 2))
    if n > 8:
        intervals = [(0, n)] + rng.sample(intervals, 6)
    for left, right in intervals:
        lo = frozenset(order[:left])
        part = frozenset(order[left:right])
        span = right-left-1
        base_rank = rank(lo)

        def minor(s):
            return rank(lo | s)-base_rank

        for comp in components(minor, part):
            if len(comp) < 2:
                continue
            for x in comp:
                # The whole component lies in this threshold forest, but
                # the paths to its members can leave the interval.
                pred = {x: None}
                todo = deque([x])
                while todo:
                    a = todo.popleft()
                    for b, w in adj[a]:
                        if w <= span and b not in pred:
                            pred[b] = a
                            todo.append(b)
                assert comp <= pred.keys()
                stats['thresholds'] += 1
                if x not in mask:
                    continue
                for m in range(1, len(comp).bit_length()):
                    k = isqrt(1 << m)
                    for y in list(pred)[:k]:
                        if y not in mask or packet[y] == packet[x]:
                            continue
                        path = [y]
                        while path[-1] != x:
                            path.append(pred[path[-1]])
                        assert len(path) <= k
                        # First change of packet along the projected path.
                        a = x
                        for b in reversed(path[:-1]):
                            u, v = owner[a], owner[b]
                            if packet[u] != packet[v]:
                                assert packet[u] == packet[x] and (u, v) in contacts
                                assert abs(pos[u]-pos[v]) <= 2*span*k
                                stats['contact checks'] += 1
                                stats['multi-hop'] += len(path) > 2
                                stats['off path'] += u not in path or v not in path
                                break
                            a = b
                        else:
                            raise AssertionError('terminal packet must change')
    stats['trials'] += 1


if __name__ == '__main__':
    rng = Random(90418)
    counts = Counter()
    for n, repetitions in [(8, 300), (24, 350)]:
        for _ in range(repetitions):
            order = rng.sample(range(n), n)
            if n == 8:
                trial(vamos, order, rng, counts)
            cols = rng.choices(range(1 << (n//2)), k=n)
            trial(lambda s: len(greedy(cols, (), s)), order, rng, counts)
    assert counts['noninjective tables'] and counts['multi-hop'] and counts['off path']
    print(dict(counts))
