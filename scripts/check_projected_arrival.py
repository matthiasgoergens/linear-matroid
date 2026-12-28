"""Terminal compression and alternating exact primal/dual decisions.

Sorting implements Kruskal as a test oracle. The comparison bound uses
a linear-comparison spanning forest routine instead.
"""
from random import Random

from check_arrival_scores import component
from check_capped_arrival import separators
from check_parallel_split import scan
from check_tight_lift import E, bits, matroids, orders, sets


def compress(edges, live):
    """Kruskal with live labels identified, then contract selected edges."""
    parent = {x: x for a, b, _ in edges for x in (a, b)}
    parent.update({x: x for x in live})
    mark = {x: x for x in live}

    def root(x):
        while x != parent[x]:
            x = parent[x]
        return x

    left = []
    for a, b, t in sorted(edges, key=lambda e: -e[2]):
        x, y = root(a), root(b)
        if x == y:
            continue
        if x in mark and y in mark:
            left.append((mark[x], mark[y], t))
        else:
            parent[y] = x
            if y in mark:
                mark[x] = mark[y]
    return left


def cap(edges, w, k):
    """Bottleneck searches with tied edge keys and distinct vertex keys."""
    from heapq import heappush, heappop

    adj = {x: {} for x in w}
    for x, y, t in edges:
        assert t <= min(w[x], w[y])
        adj[x][y] = adj[y][x] = t
    cut = separators(adj, k)
    top = {x: sorted(row, key=row.get, reverse=True)[:k+1] for x, row in adj.items()}
    ans = {}
    for s in cut:
        todo = []
        out = [(w[s], s)]

        def offer(x, p, h, j):
            if j < len(top[x]) and top[x][j] == p:
                j += 1
            if j < len(top[x]):
                y = top[x][j]
                heappush(todo, (-min(h, adj[x][y]), y, x, p, h, j))

        offer(s, None, w[s], 0)
        while todo and len(out) <= k:
            neg, y, x, p, h, j = heappop(todo)
            out.append((-neg, y))
            offer(x, p, h, j+1)
            offer(y, x, -neg, 0)
        # A bottleneck may be the weight of a removed label. Test
        # each returned vertex against the list at its own threshold.
        for _, x in out:
            part = {y for t, y in out if t >= w[x]}
            if x in part and len(part) <= k:
                ans[x] = part
    # Local floods stand in for sorting each small block and locating
    # its incident edge keys against that order by binary search.
    for x in w.keys() - cut:
        part = {x}
        stack = [x]
        while stack and not part & cut:
            for y, t in adj[stack.pop()].items():
                if t >= w[x] and y not in part:
                    stack.append(y)
                    part.add(y)
        if not part & cut:
            ans[x] = part
    return ans


def forests():
    rng = Random(417)
    for i in range(800):
        n = rng.randrange(2, 90)
        w = dict(enumerate(rng.sample(range(n), n)))
        edges = []
        for x in range(1, n):
            y = 0 if i % 3 == 0 else rng.randrange(x)
            edges.append((x, y, rng.randrange(min(w[x], w[y])+1)))
        live = set(w)
        for k in (2, 4, 16):
            live = {x for x in live if rng.randrange(3)}
            prev, edges = edges, compress(edges, live)
            exact = {x: component(prev, x, w[x]) & live for x in live}
            assert all(component(edges, x, w[x]) == c for x, c in exact.items())
            assert cap(edges, {x: w[x] for x in live}, k) == {
                x: c for x, c in exact.items() if len(c) <= k}
    print('2400 weighted forest projections passed')


def both():
    count = 0
    for bases in matroids():
        rank = [max((a & b).bit_count() for b in bases) for a in sets]
        dual = [a.bit_count() + rank[E ^ a] - rank[E] for a in sets]
        for base in bases:
            for order in orders:
                w = {x: order.index(x) for x in bits}
                trees = []
                for b, sign in ((base, 1), (E ^ base, -1)):
                    adj = [(x, -z, sign*w[x]) for z in bits if not z & b
                           for x in bits if x == z or
                           (x & b and (base ^ x ^ z) in bases)]
                    # Public graph may have cycles. Take a max forest first.
                    forest = []
                    for a, z, t in sorted(adj, key=lambda e: -e[2]):
                        if z not in component(forest, a, t):
                            forest.append((a, z, t))
                    trees.append(forest)
                live, chosen = set(bits), 0
                for k in (1, 2, 4):
                    decisions = {}
                    for i, r in enumerate((rank, dual)):
                        trees[i] = compress(trees[i], live)
                        result = cap(trees[i], {x: (-1)**i*w[x] for x in live}, k)
                        for x, c in result.items():
                            a = (chosen if not i else E ^ sum(live) ^ chosen) | sum(live-c)
                            take = (r[a | x] > r[a]) != bool(i)
                            assert decisions.setdefault(x, take) == take
                    live -= decisions.keys()
                    chosen |= sum(x for x in decisions if decisions[x])
                assert not live and chosen == scan(rank, order)
                count += 1
    print(count, 'alternating primal/dual tests passed')


if __name__ == '__main__':
    forests()
    both()
