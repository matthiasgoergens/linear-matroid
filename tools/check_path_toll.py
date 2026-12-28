"""Check pruned rank trees on all forward bipartite graphs on five ranks."""
from itertools import product, combinations
from functools import cache


@cache
def trees(lo, hi):
    if hi == lo + 1:
        return (None,)
    return tuple((m, a, b) for m in range(lo + 1, hi)
                 for a in trees(lo, m) for b in trees(m, hi))


def parts(vertices, edges):
    blocks = {frozenset([x]) for x in vertices}
    for x, y in edges:
        if x in vertices and y in vertices:
            merged = {u for u in blocks if x in u or y in u}
            blocks -= merged
            blocks.add(frozenset.union(*merged))
    return blocks


def checks(n, edges, tree, cap, budget):
    ground = set(range(n))
    roots = parts(ground, edges)
    addresses, intervals = {}, {}
    children = 0
    frontier = set()

    def length(d):
        return 2 * max(1, d.bit_length())

    def visit(u, lo, hi, node, word, fuel):
        nonlocal children
        if len(u) > cap:
            m, a, b = node
            cuts = [(v, l, h, t, word + digit)
                    for l, h, t, digit in ((lo, m, a, '0'), (m, hi, b, '1'))
                    for v in parts(u.intersection(range(l, h)), edges)]
            fee = len(cuts) * (1 + length(len(word)+1)) - length(len(word))
            share = fee * 60 // len(u)
            if share <= fuel:
                children += len(cuts)
                for cut in cuts:
                    visit(*cut, fuel-share)
                return
        frontier.add(u)
        for x in u:
            addresses[x], intervals[x] = word, (lo, hi)

    for root in roots:
        visit(root, 0, n, tree, '', budget * 60)
    header = sum(length(len(addresses[min(u)])) for u in frontier)
    assert children + header <= budget*n + 2*len(roots)
    active_count = 0
    for depth in range(1, n):
        active = {x for x in ground if len(addresses[x]) >= depth}
        matching = [(x, y) for x, y in edges
                    if addresses[x][:depth] == addresses[y][:depth]]
        active_count += len(parts(active, matching))
    assert active_count == children
    internal = []
    for x, y in edges:
        if any(x in u and y in u for u in frontier):
            internal.append((x, y))
        else:
            assert x < intervals[x][1] <= intervals[y][0] <= y
    assert parts(ground, internal) == frontier


def main():
    n = 5
    cases = 0
    for rows in product((False, True), repeat=n):
        possible = [(x, y) for x, y in combinations(range(n), 2)
                    if rows[x] and not rows[y]]
        for mask in product((False, True), repeat=len(possible)):
            edges = [e for e, keep in zip(possible, mask) if keep]
            for tree, cap, budget in product(trees(0, n), (1, 2, 3), (1, 2, 4, 8, 32)):
                checks(n, edges, tree, cap, budget)
                cases += 1
    print(cases, "rank-tree checks passed")


if __name__ == '__main__':
    main()
