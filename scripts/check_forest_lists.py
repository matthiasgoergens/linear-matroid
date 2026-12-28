"""Small exhaustive checks for recursive SEAL forest/list coding.

The instances are arbitrary directed fundamental graphs of a bipartite form:
every edge is winner -> outsider and points forward in the supplied order.
"""
from itertools import combinations, permutations


def components(vertices, edges):
    vertices = set(vertices)
    parent = {v: v for v in vertices}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for x, y in edges:
        if x not in vertices or y not in vertices:
            continue
        a, b = find(x), find(y)
        if a != b:
            parent[b] = a
    out = {}
    for v in vertices:
        out.setdefault(find(v), set()).add(v)
    return list(out.values())


def forest(vertices, edges):
    """True iff edges form an acyclic forest on the named vertices."""
    parent = {v: v for v in vertices}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for x, y in edges:
        a, b = find(x), find(y)
        if a == b:
            return False
        parent[b] = a
    return True


def canonical(parts):
    return frozenset(frozenset(p) for p in parts)


def run_case(winners, losers, order, graph):
    V = set(winners) | set(losers)
    where = {x: i for i, x in enumerate(order)}
    assert all(where[x] < where[y] for x, y in graph)
    adjacency = {x: set() for x in V}
    for x, y in graph:
        adjacency[x].add(y)
        adjacency[y].add(x)

    # The edge log is the sole degree code: an edge is logged exactly where
    # the recursive construction inserts it.
    log = []                    # (x, y, depth)
    nodes = []                  # audit records for each recursive call
    covered = set()

    def add_edge(x, y, depth):
        e = (x, y) if x in winners else (y, x)
        assert e in graph
        log.append((e[0], e[1], depth))

    def connect_tree(block, child_edges, depth):
        chosen = list(child_edges)
        parts = components(block, chosen)
        # Extend the child forests with graph edges to a spanning tree.
        while len(parts) > 1:
            joined = False
            for x in sorted(block):
                for y in sorted(adjacency[x] & block):
                    px = next(i for i, p in enumerate(parts) if x in p)
                    py = next(i for i, p in enumerate(parts) if y in p)
                    if px != py:
                        chosen.append((x, y))
                        add_edge(x, y, depth)
                        parts = components(block, chosen)
                        joined = True
                        break
                if joined:
                    break
            assert joined, ("cannot extend child forests", block, parts)
        assert len(chosen) == len(block) - 1 and forest(block, chosen)
        return chosen

    def recurse(U, depth):
        U = set(U)
        ordered = [x for x in order if x in U]
        m = len(U)
        if m <= 2:
            es = [e for e in graph if e[0] in U and e[1] in U]
            # A connected leaf is already sorted; its unique edge is the leaf tree.
            assert len(components(U, es)) == 1
            chosen = es[:1]
            if chosen:
                add_edge(*chosen[0], depth)
            listing = sorted(U, key=where.get)
            for x, y in graph:
                if x in U and y in U:
                    assert listing.index(x) < listing.index(y)
                    covered.add((x, y))
            nodes.append((U, depth, [U], [], chosen))
            return chosen

        cap = m // 2
        active = set(x for x in U if x in winners)
        closed = []               # (block, trigger)
        for y in ordered:
            if y not in losers:
                continue
            active.add(y)
            comp = next(c for c in components(active, graph) if y in c)
            if len(comp) > cap:
                closed.append((set(comp), y))
                active -= comp

        terminals = components(active, graph)
        blocks = [b for b, _ in closed] + terminals
        assert canonical(components(U, graph)) == canonical([U])
        assert all(len(c) <= cap for c in terminals)

        node_edges = []
        for block, trigger in closed:
            survivors = block - {trigger}
            child_parts = components(survivors, graph)
            child_edges = []
            for child in child_parts:
                child_edges.extend(recurse(child, depth + 1))
            node_edges.extend(connect_tree(block, child_edges, depth))
        for block in terminals:
            child_edges = recurse(block, depth + 1)
            node_edges.extend(connect_tree(block, child_edges, depth))

        # One list for this node, in block order. Terminals are last. Winners
        # use their block number; outsiders use the greatest earlier adjacent
        # block, with triggers assigned their own block.
        bno = {x: i + 1 for i, block in enumerate(blocks) for x in block}
        trigger_of = {t: bno[t] for _, t in closed}
        key = {}
        for x in U:
            if x in winners:
                key[x] = bno[x]
            elif x in trigger_of:
                key[x] = trigger_of[x]
            else:
                earlier = [bno[z] for z in adjacency[x] & U
                           if z in winners and bno[z] < bno[x]]
                key[x] = max(earlier, default=0)
        listing = sorted(U, key=lambda x: (key[x], 0 if x in winners else 1,
                                           x))
        for i, x in enumerate(listing):
            if x not in winners:
                continue
            for y in listing[i + 1:]:
                if y in losers:
                    assert where[x] < where[y], ("false forward pair", x, y, listing)
        for x, y in graph:
            if x in U and y in U and listing.index(x) < listing.index(y):
                covered.add((x, y))
        nodes.append((U, depth, blocks, closed, node_edges))
        return node_edges

    whole = components(V, graph)
    for C in whole:
        recurse(C, 0)

    assert covered == set(graph), ("uncovered graph edges", set(graph) - covered)

    # Every recursive node's degree vector is reconstructed from edge labels
    # at this depth or deeper. Enumerate all small acyclic realisations and
    # ensure they recover exactly the same block components.
    assert len(log) <= len(V) and forest(V, [(x, y) for x, y, _ in log])
    tags = {x: sorted(d for a, b, d in log if x in (a, b)) for x in V}
    for U, depth, blocks, closed, intended_edges in nodes:
        deg = {x: sum(d >= depth for d in tags[x]) for x in U}
        assert deg == {x: sum(x in e for e in intended_edges) for x in U}
        target = canonical(blocks)
        candidates = [e for e in graph if e[0] in U and e[1] in U]
        found = False
        for es in combinations(candidates, sum(deg.values()) // 2):
            if not forest(U, es):
                continue
            d = {x: sum(x in e for e in es) for x in U}
            if d != deg:
                continue
            found = True
            assert canonical(components(U, es)) == target, (
                "ambiguous forest decoding", U, depth, deg, target, es)
        assert found, ("no forest realisation", U, depth, deg)


def main():
    cases = 0
    # Exhaust all forward-edge masks for these small side sizes, and every
    # permutation of the vertices; the chosen order fixes the compatible mask.
    for nw, nl in ((1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 3)):
        W = tuple(range(nw))
        L = tuple(range(nw, nw + nl))
        for order in permutations(W + L):
            pos = {x: i for i, x in enumerate(order)}
            possible = [(x, y) for x in W for y in L if pos[x] < pos[y]]
            for mask in range(1 << len(possible)):
                graph = tuple(possible[i] for i in range(len(possible))
                              if mask & (1 << i))
                # Disconnected graphs are independent root calls; isolated
                # vertices are harmless singleton leaves.
                run_case(set(W), set(L), order, graph)
                cases += 1
    print("forest/list cases:", cases)


if __name__ == "__main__":
    main()
