"""Exhaust cell-end closing and prices on forward bipartite graphs."""
from random import Random


def components(vertices, adj):
    left = set(vertices)
    while left:
        part = {left.pop()}
        todo = list(part)
        while todo:
            more = adj[todo.pop()] & left
            todo.extend(more)
            part.update(more)
            left -= more
        yield part


def audit(n, winners, edges, cuts, a):
    adj = [set() for _ in range(n+1)]
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    piece, price, large = {}, {}, set()
    live = set()
    lo = 0
    for hi in sorted(cuts | {n}):
        fresh = set(range(lo+1, hi+1))
        live.update(fresh)
        within = list(components(fresh, adj))
        for block in components(live, adj):
            if len(block) <= a:
                continue
            live -= block
            for part in components(block - fresh, adj):
                assert len(part) <= a
                for x in part:
                    piece[x] = min(part)
                    if x in winners:
                        price[x] = lo
            for part in components(block & fresh, adj):
                assert part in within
                for x in part:
                    piece[x] = min(part)
                    if x in winners:
                        price[x] = hi
        for part in within:
            if len(part) > a:
                large.update(part)
                assert part.isdisjoint(live)
                assert all(piece[x] == min(part) for x in part)
        lo = hi
    for part in components(live, adj):
        assert len(part) <= a
        for x in part:
            piece[x] = min(part)
    assert len(piece) == n
    # Every final piece lies entirely on one side of the size test.
    assert {piece[x] for x in large}.isdisjoint(
        piece[x] for x in piece if x not in large)
    crossing = [(x, y) for x, y in edges if piece[x] != piece[y]]
    for x, y in crossing:
        assert x not in live and x in price
        price[y] = max(price.get(y, 0), price[x])
    for x, y in crossing:
        assert x <= price[x] <= price[y] < y
    return len(crossing)


def subset(xs, mask):
    return {x for i, x in enumerate(xs) if mask >> i & 1}


if __name__ == '__main__':
    cases = crossings = 0
    for n in range(1, 6):
        labels = set(range(1, n+1))
        for mask in range(1 << n):
            winners = subset(sorted(labels), mask)
            possible = [(x, y) for x in winners for y in labels - winners if x < y]
            for g in range(1 << len(possible)):
                edges = subset(possible, g)
                for split in range(1 << (n-1)):
                    cuts = subset(range(1, n), split)
                    for a in range(1, n+1):
                        crossings += audit(n, winners, edges, cuts, a)
                        cases += 1
    print(f"{cases} exhaustive cases, {crossings} interpiece arcs passed.")
    rng = Random(119)
    crossings = 0
    for _ in range(1000):
        n = rng.randint(6, 40)
        labels = set(range(1, n+1))
        winners = {x for x in labels if rng.randrange(2)}
        edges = {(x, y) for x in winners for y in labels - winners if x < y and not rng.randrange(4)}
        cuts = {x for x in labels if not rng.randrange(3)}
        crossings += audit(n, winners, edges, cuts, rng.randint(1, n))
    print(f"1000 random cases, {crossings} interpiece arcs passed.")
