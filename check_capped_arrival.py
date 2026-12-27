"""Test separator searches for capped suffix components and greedy membership."""
from heapq import heappop, heappush, nlargest
from itertools import groupby
from random import Random

from check_arrival_scores import component
from check_parallel_split import scan
from check_tight_lift import E, bits, matroids, orders, sets


def separators(adj, k):
    parent, order = {}, []
    for root in adj:
        if root in parent:
            continue
        parent[root] = None
        todo = [root]
        while todo:
            x = todo.pop()
            order.append(x)
            for y in adj[x]:
                if y != parent[x]:
                    assert y not in parent
                    parent[y] = x
                    todo.append(y)
    size = dict.fromkeys(adj, 1)
    cut = set()
    for x in reversed(order):
        if size[x] > k:
            cut.add(x)
        elif parent[x] is not None:
            size[parent[x]] += size[x]
    assert len(cut) * (k + 1) <= len(adj)
    return cut


def search(s, top, w, k):
    """Lazy best-first traversal. One pending child per expanded vertex."""
    todo = []

    def offer(x, parent, cap, j):
        if j < len(top[x]) and top[x][j] == parent:
            j += 1
        if j < len(top[x]):
            y = top[x][j]
            heappush(todo, (-min(cap, w[y]), y, x, parent, cap, j))

    yield w[s], s
    offer(s, None, w[s], 0)
    for _ in range(k):
        if not todo:
            return
        neg, y, x, parent, cap, j = heappop(todo)
        yield -neg, y
        offer(x, parent, cap, j+1)
        offer(y, x, -neg, 0)


def flood(adj, x, w, stops):
    seen = {x}
    todo = [x]
    while todo:
        for y in adj[todo.pop()]:
            if y not in seen and w[y] >= w[x]:
                if y in stops:
                    return None
                seen.add(y)
                todo.append(y)
    return seen


def capped(adj, w, k):
    cut = separators(adj, k)
    top = {x: nlargest(k+1, adj[x], key=w.get) for x in adj}
    ans = dict.fromkeys(adj)
    at = {v: x for x, v in w.items()}
    for s in cut:
        prefix = set()
        for t, batch in groupby(search(s, top, w, k), key=lambda a: a[0]):
            prefix.update(y for _, y in batch)
            if len(prefix) > k:  # This bottleneck tie may be incomplete.
                break
            x = at[t]
            assert x in prefix
            assert ans[x] is None or ans[x] == prefix
            ans[x] = prefix.copy()
    unseen = adj.keys() - cut
    while unseen:
        block = {unseen.pop()}
        todo = list(block)
        boundary = set()
        while todo:
            for y in adj[todo.pop()]:
                if y in cut:
                    boundary.add(y)
                elif y in unseen:
                    unseen.remove(y)
                    block.add(y)
                    todo.append(y)
        assert len(block) <= k
        # Many separator neighbours are possible. Only compare each
        # against the sorted block, then flood using public ranks.
        ordered = sorted(block, key=w.get)
        local_rank = {x: j for j, x in enumerate(ordered)}
        for y in boundary:
            lo, hi = 0, len(block)
            while lo < hi:
                mid = (lo + hi) // 2
                if w[ordered[mid]] < w[y]:
                    lo = mid+1
                else:
                    hi = mid
            local_rank[y] = lo-1
        for x in block:
            local = flood(adj, x, local_rank, cut)
            if local is not None:
                assert ans[x] is None
                ans[x] = local
    return ans


def staged(adj, w):
    """Recover every component, treating finished subtrees as permanent."""
    ans = {}
    k = 2
    while len(ans) < len(adj):
        live = adj.keys() - ans.keys()
        torso = {x: [y for y in adj[x] if y in live] for x in live}
        expand = {x: {x} for x in live}
        unseen = set(ans)
        while unseen:
            part = {unseen.pop()}
            todo = list(part)
            boundary = set()
            while todo:
                for y in adj[todo.pop()]:
                    if y in live:
                        boundary.add(y)
                    elif y in unseen:
                        unseen.remove(y)
                        part.add(y)
                        todo.append(y)
            if not boundary:
                continue
            hub = max(boundary, key=w.get)
            assert w[hub] < min(w[z] for z in part)  # test only
            expand[hub].update(part)
            for y in boundary - {hub}:
                torso[hub].append(y)
                torso[y].append(hub)
        for x, c in capped(torso, w, k).items():
            if c is not None:
                ans[x] = set().union(*(expand[y] for y in c))
        k *= k
    return ans


def forests():
    rng = Random(241)
    count = 0
    for i in range(300):
        n = rng.randrange(1, 120)
        adj = {x: [] for x in range(n)}
        for x in range(1, n):
            if i % 4 == 3 and rng.randrange(6) == 0:
                continue
            y = (0, x-1, rng.randrange(x), rng.randrange(x))[i % 4]
            adj[x].append(y)
            adj[y].append(x)
        w = dict(enumerate(rng.sample(range(n), n)))
        exact = {x: flood(adj, x, w, set()) for x in adj}
        assert staged(adj, w) == exact
        for k in (1, 2, 3, 8, n, rng.randint(1, n)):
            assert capped(adj, w, k) == {
                x: c if len(c) <= k else None for x, c in exact.items()}
            count += 1
    print(count, 'forest/cap tests passed')


def reference():
    count = 0
    for bases in matroids():
        r = [max((a & b).bit_count() for b in bases) for a in sets]
        for base in bases:
            arcs = [(b, -x) for b in bits if b & base for x in bits
                    if not x & base and (base ^ b ^ x) in bases]
            arcs += [(x, -x) for x in bits if not x & base]
            for order in orders:
                w = {x: order.index(x) for x in order}
                g = scan(r, order)
                edges = [(a, b, w[a]) for a, b in arcs]
                # Kruskal on the stars, then replace each hub by its
                # heaviest incident label before dropping that hub.
                hubs = {b: [] for _, b in arcs}
                forest = []
                for a, b, t in sorted(edges, key=lambda e: -e[2]):
                    if b not in component(forest, a, t):
                        forest.append((a, b, t))
                        hubs[b].append(a)
                adj = {x: [] for x in bits}
                for block in hubs.values():
                    for y in block[1:]:
                        adj[block[0]].append(y)
                        adj[y].append(block[0])
                exact = {x: component(edges, x, w[x]) & set(bits) for x in bits}
                assert staged(adj, w) == exact
                for x, part in exact.items():
                    outside = E ^ sum(part)
                    assert bool(x & g) == (r[outside | x] > r[outside])
                for k in range(1, len(bits)+1):
                    assert capped(adj, w, k) == {
                        x: c if len(c) <= k else None for x, c in exact.items()}
                count += 1
    print(count, 'matroid/reference/order triples passed at every cap')


if __name__ == '__main__':
    forests()
    reference()
