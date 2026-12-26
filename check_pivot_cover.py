"""Exhaust the 3 by 3 bipartite graphs and all vertex orders.

Test the scan with explicit adjacency in place of comparison primitives.
The edges can all be realised by putting the keys before the rows.
"""
from itertools import permutations

ROWS, KEYS = 7, 56
ORDERS = list(permutations(range(6)))


def scan(adj, order, live):
    for v in order:
        if live >> v & 1:
            live &= ~((1 << v) | adj[v])
    return live


def blocked(adj, mask):
    return sum(1 << v for v in range(6) if adj[v] & mask)


def halves(adj, order):
    if len(order) < 2:
        return sum(1 << v for v in order)
    h = len(order) // 2
    kept = halves(adj, order[:h])
    suffix = order[h:]
    active = sum(1 << v for v in suffix) & ~blocked(adj, kept)
    for v in suffix:
        if active >> v & 1:
            kept |= 1 << v
            active &= ~adj[v]
    return kept


def matching(adj, rows, keys=KEYS):
    if not rows:
        return 0
    v = rows.bit_length() - 1
    rest = rows ^ (1 << v)
    return max([matching(adj, rest, keys)] + [
        1 + matching(adj, rest, keys ^ (1 << w))
        for w in range(3, 6) if adj[v] & keys & (1 << w)])


def check(bits):
    adj = [0] * 6
    for i in range(9):
        if bits >> i & 1:
            v, w = i // 3, 3 + i % 3
            adj[v] |= 1 << w
            adj[w] |= 1 << v
    counts = [0] * 64
    residual = 0
    for order in ORDERS:
        live = 63
        kept = 0
        for i, v in enumerate(order):
            if i == 3:
                residual += sum((adj[u] & live).bit_count()
                                for u in range(3) if live >> u & 1)
            if live >> v & 1:
                kept |= 1 << v
                live = scan(adj, [v], live)
        assert kept == halves(adj, order)
        assert not kept & blocked(adj, kept)
        counts[63 ^ kept] += 1

    def mass(mask):
        return sum(c * (s & mask).bit_count() for s, c in enumerate(counts))

    optimum = len(ORDERS) * matching(adj, ROWS)
    assert residual <= optimum
    assert mass(ROWS) == mass(KEYS) and optimum <= mass(63)
    for a in range(8):
        assert mass(a) <= len(ORDERS) * matching(adj, a)


if __name__ == '__main__':
    for graph in range(512):
        check(graph)
    print('512 graphs x 720 orders passed, including all row subsets')
