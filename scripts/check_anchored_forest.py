"""Check anchored prefix coding on binary, uniform and Vámos matroids."""
from collections import Counter
from itertools import product
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_contact_forest import degree, degree_table, forest
from check_hidden_packets import exchanges
from check_split_forest import dsu


def split(n, tree, marks):
    _, join = dsu(n+1)
    for x in marks:
        join(x, n)
    keep, skip = [], []
    for e in tree:
        (keep if join(*e) else skip).append(e)
    return keep, skip


def compress(n, tree, anchors, terminals, depth):
    first, _ = split(n, sorted(tree, key=depth.get, reverse=True), anchors)
    contract, bridges = split(n, first, terminals)
    find, join = dsu(n)
    for e in contract:
        join(*e)
    owner = {find(t): t for t in terminals}
    assert len(owner) == len(terminals)
    adj = {t: {} for t in terminals}
    for x, y in bridges:
        u, v = owner[find(x)], owner[find(y)]
        assert u != v and v not in adj[u]
        adj[u][v] = adj[v][u] = depth[x, y]
    return adj


def decode(adj, anchors, h, flips, seeds):
    result = dict.fromkeys(adj, 0)
    for d in range(h):
        seen = set()
        for x in sorted(adj, key=lambda v: (v not in anchors, v)):
            if x in seen:
                continue
            bit = anchors[x] >> (h-1-d) & 1 if x in anchors else next(seeds)
            todo = [(x, bit)]
            while todo:
                v, b = todo.pop()
                seen.add(v)
                result[v] = 2*result[v] + b
                for y, s in adj[v].items():
                    if s >= d and y not in seen:
                        todo.append((y, b ^ (s == d and flips[v, y])))
    assert next(seeds, None) is None
    return result


def unequal(adj, a, t, depths, full_counts):
    # Root at the anchor if present. Only the child's depth is charged.
    todo = sorted(adj, key=lambda x: x not in a, reverse=True)
    seen, parents = set(), {}
    while todo:
        x = todo.pop()
        if x in seen:
            continue
        seen.add(x)
        for y, s in adj[x].items():
            if y not in seen:
                parents[y] = s
                todo.append(y)
    assert not a.intersection(parents)
    for d, c in enumerate(full_counts):
        roots = {x for x in t if parents.get(x, -1) < d < depths[x]}
        assert len(roots) == c
    assert sum(max(0, depths[x]-s) for x, s in parents.items()) <= len(parents)+sum(full_counts)


def check(rank, words, h, masks, stats, depths=None):
    if depths is None:
        depths = [h]*len(words)
    n = len(words)
    ids = set(range(n))
    order = sorted(range(n), key=words.__getitem__)
    basis = scan(rank, set(), order)
    edges = sorted(exchanges(rank, ids, basis))
    q = {x: n*int(format(words[x], 'b'), 4) + i for i, x in enumerate(order)}
    tree = forest(n, sorted(edges, key=lambda e: q[e[1]]-q[e[0]]))
    if n <= 6:
        table, _ = degree_table(n, tuple(edges))
        assert table[degree(n, tree)] == tree
    depth = {(x, y): h-(words[x] ^ words[y]).bit_length() for x, y in edges}
    for mask in masks:
        a = {x for x in ids if mask[x] == 1}
        t = {x for x in ids if mask[x] == 2}
        adj = compress(n, tree, a, a | t, depth)
        flips = {(x, y): (words[x] ^ words[y]) >> (h-1-s) & 1
                 for x in adj for y, s in adj[x].items() if s < h}
        seeds, counts, active = [], [], []
        for d in range(h+1):
            full, merge = dsu(n)
            short, link = dsu(n)
            for e in edges:
                if depth[e] >= d:
                    merge(*e)
            for x in adj:
                for y, s in adj[x].items():
                    if s >= d and x < y:
                        assert link(x, y)
            c = len(set(map(full, t)) - set(map(full, a)))
            marked = set(map(short, a))
            assert len(marked) == len(a)
            roots = {}
            for x in sorted(t):
                if short(x) not in marked:
                    roots.setdefault(short(x), x)
            assert len(roots) == c
            counts.append(c)
            active.append(len({full(x) for x in t if depths[x] > d} - set(map(full, a))))
            if d < h:
                seeds.extend(words[x] >> (h-1-d) & 1 for x in roots.values())
        unequal(adj, a, t, depths, active)
        cost = sum(h-s for x in adj for y, s in adj[x].items() if x < y)
        assert cost == sum(counts) - (h+1)*counts[0]
        assert cost + len(seeds) <= n + 2*sum(counts[:-1])
        recovered = decode(adj, {x: words[x] for x in a}, h, flips, iter(seeds))
        assert all(recovered[x] == words[x] for x in adj)
        stats['trials'] += 1
        stats['even parity'] += list(flips.values()).count(0)//2


if __name__ == '__main__':
    stats = Counter()
    for w in product(range(4), repeat=4):
        check(lambda s: min(2, len(s)), w, 2, product(range(3), repeat=4), stats)
    rng = Random(79312)
    for n in (6, 8, 20):
        for _ in range(500):
            cols = rng.choices(range(1 << (n//2)), k=n)
            h = rng.randrange(9)
            # Random prefix-free leaves padded on the right with zeros.
            leaves = [(0, 0)]
            for d in range(h):
                leaves = [z for w, j in leaves for z in
                          ([(w, d+1), (w+(1 << (h-1-d)), d+1)]
                           if j == d and rng.randrange(5) else [(w, j)])]
            words, depths = zip(*rng.choices(leaves, k=n))
            rank = vamos if n == 8 else lambda s: len(greedy(cols, (), s))
            check(rank, words, h, [rng.choices(range(3), k=n) for _ in range(4)], stats, depths)
    assert stats['even parity']
    print(dict(stats))
