"""Exhaust active graphs and orders using explicit edges for batch primitives."""
from itertools import combinations, permutations


def victims(adj, order):
    kept = 0
    for i in order:
        if not adj[i] & kept:
            kept |= 1 << i
    return sum(1 << i for i in order) ^ kept


def extend(adj, order, h, child, cap):
    if child is None:
        return None
    kept = sum(1 << i for i in order[:h]) ^ child
    suffix = order[h:]
    retired = sum(1 << i for i in suffix if adj[i] & kept)
    if (child | retired).bit_count() > cap:
        return None
    live = [i for i in suffix if not (retired >> i & 1)]
    result = child | retired | victims(adj, live)
    return result if result.bit_count() <= cap else None


def check(n):
    edges = list(combinations(range(n), 2))
    orders = list(permutations(range(n)))
    count = 0
    for graph in range(1 << len(edges)):
        adj = [0] * n
        for j, (u, v) in enumerate(edges):
            if graph >> j & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        for order in orders:
            want = victims(adj, order)
            for h in range(n + 1):
                child = victims(adj, order[:h])
                for cap in range(n):
                    got = extend(adj, order, h,
                                 child if child.bit_count() <= cap else None, cap)
                    assert got == (want if want.bit_count() <= cap else None)
                    count += 1
    return count


if __name__ == '__main__':
    print(sum(check(n) for n in range(1, 6)), 'graph/order/split/cap cases')
