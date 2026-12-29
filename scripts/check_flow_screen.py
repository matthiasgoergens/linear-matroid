"""Exhaust the five-vertex bipartite graphs and all common groupings."""
from fractions import Fraction as F
from itertools import product


def partitions(n):
    if not n:
        yield ()
        return
    for p in partitions(n - 1):
        for group in range(max(p, default=-1) + 2):
            yield p + (group,)


def matching(edges):
    if not edges:
        return 0
    x, y = edges[0]
    return max(matching(edges[1:]),
               1 + matching([(u, v) for u, v in edges if u != x and v != y]))


def check(left, right, edges, group):
    # p=1/2, with 1/4 units of capacity on cross-group edges.
    k = max(group) + 1
    best_mass = -1
    for amounts in product(*(range(5 if group[x] == group[y] else 2)
                              for x, y in edges)):
        if sum(amounts) <= best_mass:
            continue
        load = [0] * len(group)
        for (x, y), w in zip(edges, amounts):
            load[x] += w
            load[y] += w
        if max(load) <= 4:
            best_mass, f = sum(amounts), amounts

    def cut(mask):
        return 4 * mask.bit_count() + sum(
            4 if group[x] == group[y] else 1 for x, y in edges
            if not mask & ((1 << x) | (1 << y)))

    assert best_mass == min(map(cut, range(1 << len(group))))
    samples = 1 << k
    zsum = proposed = excess = 0
    for mask in range(samples):
        sub = []
        loads = [0] * len(group)
        for (x, y), w in zip(edges, f):
            i, j = group[x], group[y]
            if mask >> i & mask >> j & 1:
                sub.append((x, y))
                t = w if i == j else 2 * w
                loads[x] += t
                loads[y] += t
        z = matching(sub)
        start = sum(loads) // 2
        loss = sum(max(0, x - 4) for x in loads)
        assert 4 * z >= start - loss
        proposed += start
        excess += loss
        zsum += z
    n = len(left) + len(right)
    b = max(group.count(i) for i in range(k))
    assert proposed * 2 == samples * best_mass
    assert 2 * zsum <= samples * matching(edges)
    # Conditional variance bound with (1-p) retained.
    assert F(2 * excess, 4 * samples * n) ** 2 <= F(b, 4)


if __name__ == "__main__":
    left, right = range(2), range(2, 5)
    pairs = list(product(left, right))
    count = 0
    for mask in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
        for group in partitions(5):
            check(left, right, edges, group)
            count += 1
    print(count, "graph and partition cases passed")
