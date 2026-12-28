"""Check weighted graphic continuations. Run python3 -B scripts/check_spokes.py.

Vertices of H are 0,...,n-1. Edge i < n joins i to hub n. Remaining
edge IDs index H in input order. Higher (weight, ID) wins. Only the
Boruvka phase is metered. The Cartesian preprocessing sees no exterior
weights, and the reference exterior forest construction sees no spokes.
"""
from itertools import combinations, permutations, product
from random import Random


def cartesian_depth(spokes, exterior):
    """Recursively remove the maximum in each component of H.

    The first root in a connected set is its unique shallowest vertex.
    This simple reference preprocessing may be expensive.
    """
    adj = [set() for _ in spokes]
    for u, v in exterior:
        adj[u].add(v)
        adj[v].add(u)
    depth = {}
    pending = [(set(range(len(spokes))), 0)]
    while pending:
        remaining, d = pending.pop()
        while remaining:
            u = remaining.pop()
            component = {u}
            stack = [u]
            while stack:
                for v in adj[stack.pop()]:
                    if v in remaining:
                        remaining.remove(v)
                        component.add(v)
                        stack.append(v)
            root = max(component, key=lambda i: (spokes[i], i))
            depth[root] = d
            component.remove(root)
            if component:
                pending.append((component, d + 1))
    return depth


class Components:
    def __init__(self, count):
        self.parent = list(range(count))

    def find(self, x):
        p = self.parent
        while p[x] != x:
            p[x] = p[p[x]]
            x = p[x]
        return x

    def join(self, x, y):
        x, y = self.find(x), self.find(y)
        if x == y:
            return False
        self.parent[min(x, y)] = max(x, y)  # hub always represents itself
        return True


def kruskal(count, edges, priority):
    groups = Components(count)
    return {i for i in sorted(edges, key=priority, reverse=True)
            if groups.join(*edges[i])}


def continuation(depth, forest, better):
    """Only better has access to priorities, and it forbids spoke pairs."""
    n = len(depth)
    hub = n
    groups = Components(n + 1)
    active = {i: i for i in range(n)}  # nonhub cluster -> best spoke
    tree = set()
    rounds = []
    while active:
        c = len(active)
        rounds.append(c)
        boundary = {}  # retain one exterior edge to the hub per cluster
        interior = {}
        for i, (u, v) in forest.items():
            x, y = groups.find(u), groups.find(v)
            if x == y:
                continue
            if hub in (x, y):
                z = min(x, y)
                if z not in boundary or better(i, boundary[z]):
                    boundary[z] = i
            else:
                interior[i] = (x, y)

        # The interior graph remains a forest. Removed boundary edges
        # cannot be useful later since their endpoints stay contracted.
        assert len(interior) < c
        forest = {i: forest[i] for i in (*interior, *boundary.values())}
        best = active.copy()
        for x, i in boundary.items():
            if better(i, best[x]):
                best[x] = i
        for i, (x, y) in interior.items():
            for z in (x, y):
                if better(i, best[z]):
                    best[z] = i

        # All choices are made before contraction. Deduplicate mutual picks.
        for i in set(best.values()):
            u, v = (i, hub) if i < n else forest[i]
            merged = groups.join(u, v)
            assert merged
            tree.add(i)

        # Every surviving cluster is H-connected. Its shallowest vertex
        # must be among the old cluster maxima. Depth is unweighted data.
        old, active = active, {}
        for x, spoke in old.items():
            z = groups.find(x)
            if z != hub and (z not in active or depth[spoke] < depth[active[z]]):
                active[z] = spoke
        assert 2 * len(active) <= c
    return tree, rounds


def check(spokes, exterior, weights):
    n = len(spokes)
    assert len(exterior) == len(weights)
    depth = cartesian_depth(spokes, exterior)
    edges = dict(enumerate(exterior, n))
    ids = kruskal(n, edges, lambda i: (weights[i - n], i))
    forest = {i: edges[i] for i in ids}
    priorities = tuple(spokes) + tuple(weights)

    def priority(i):
        return priorities[i], i

    calls = 0

    def better(i, j):
        nonlocal calls
        assert i >= n or j >= n
        calls += 1
        return priority(i) > priority(j)

    tree, rounds = continuation(depth, forest, better)
    # Per round at most 2(c-1) interior and c boundary probes. Every
    # comparison thinning the boundary permanently removes a forest edge.
    assert calls <= sum(3*c - 2 for c in rounds) + len(forest)
    assert calls < 7*n if n else calls == 0
    edges.update((i, (i, n)) for i in range(n))
    assert tree == kruskal(n + 1, edges, priority), (spokes, exterior, weights, tree)
    return calls, len(rounds)


def cases():
    # All strict orders for complete exteriors up to 3 vertices.
    for n in range(4):
        edges = list(combinations(range(n), 2))
        for order in permutations(range(n + len(edges))):
            yield order[:n], edges, order[n:]

    # Every simple graph on four vertices with every binary weight assignment.
    pairs = list(combinations(range(4), 2))
    for state in product((None, 0, 1), repeat=len(pairs)):
        edges = [e for e, w in zip(pairs, state) if w is not None]
        weights = [w for w in state if w is not None]
        for spokes in product(range(2), repeat=4):
            yield spokes, edges, weights

    # Contracting both endpoints into the hub creates competing exterior
    # edges to the middle cluster. Its best spoke wins only the second case.
    for w in (0, 3):
        yield [10, w, w, 10], [(0, 1), (1, 2), (2, 3)], [1, 5, 2]

    # Balanced merges take logarithmically many rounds. A heavy central
    # spoke in a star also tests exterior edges newly incident to the hub.
    for n in (8, 32, 128):
        yield [0]*n, [(i-1, i) for i in range(1, n)], [n - (i & -i) for i in range(1, n)]
        yield [n] + [0]*(n-1), [(0, i) for i in range(1, n)], [1]*(n-1)

    rng = Random(8172)
    for _ in range(500):
        n = rng.randrange(1, 70)
        edges = [(rng.randrange(n), rng.randrange(n)) for _ in range(rng.randrange(6*n))]
        yield [rng.randrange(13) for _ in range(n)], edges, [rng.randrange(13) for _ in edges]


if __name__ == "__main__":
    results = [check(*case) for case in cases()]
    print(f"{len(results)} cases passed, at most {max(r for _, r in results)} rounds")
