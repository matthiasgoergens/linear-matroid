"""Exhaustive small bipartite exchange graphs and strict weight orders."""
from collections import Counter
from itertools import combinations, permutations, product


def check(rows, rank, k, winners=3):
    # Reconstruct the top sets by counts.
    n = len(rank)
    active = [y for y in rows if len(rows[y]) >= k]
    top = {y: sorted(rows[y], key=rank.__getitem__)[-k:] for y in active}
    counts = Counter(x for y in active for x in top[y])
    choices = (combinations(sorted(rows[y]), k) for y in active)
    (decoded,) = [dict(zip(active, map(set, a))) for a in product(*choices)
                  if Counter(x for s in a for x in s) == counts]
    pred = {x: set() for x in range(winners)}
    for y, s in decoded.items():
        for x in s:
            pred[x].update(rows[y] - s)
    pi = []
    while len(pi) < winners:
        pi.append(next(x for x in pred if x not in pi and pred[x] <= set(pi)))
    order = sorted(active, key=lambda y: (min(map(pi.index, decoded[y])), y))
    lo = {y: rank[top[y][0]] for y in active}
    hi = {y: rank[y]-1 for y in active}
    col, price = {}, {}
    for y in order:
        rev = [z for z in col if lo[z] > hi[y]]
        for z in rev:
            assert decoded[z].isdisjoint(rows[y])
            assert decoded[y].isdisjoint(rows[z])
        col[y] = 1 + max((col[z] for z in rev), default=0)
        price[y] = max(lo[z] for z in col if col[z] == col[y])
        assert lo[y] <= price[y] <= hi[y]
    # Brute-force all colourings with one fewer colour.
    for a in product(range(max(col.values(), default=0)-1), repeat=len(order)):
        if order:
            assert any(a[i] == a[j] and lo[order[i]] > hi[order[j]]
                       for i, j in combinations(range(len(order)), 2))
    hist = Counter(price.values())
    stream = [col[y] for y in sorted(order, key=price.get)]
    recovered = {}
    for v, c in zip(sorted(hist.elements()), stream):
        y = next(y for y in order if col[y] == c and y not in recovered)
        recovered[y] = v
    assert recovered == price
    covered = {y: rows[y] - set(top[y][1:]) for y in active}
    for x in pi:
        recovered[x] = min((price[y] for y in active if x in covered[y]), default=n)
    for y in rows:
        assert sum(not (rank[x] <= recovered[x] <= recovered.get(y, 0) < rank[y])
                   for x in rows[y]) < k
    return max(col.values(), default=0)


if __name__ == '__main__':
    tally = Counter()
    for ranks in permutations(range(1, 7)):
        edges = [(x, y) for x in range(3) for y in range(3, 6) if ranks[x] < ranks[y]]
        for mask in range(1 << len(edges)):
            graph = {y: set() for y in range(3, 6)}
            for i, (x, y) in enumerate(edges):
                if mask >> i & 1:
                    graph[y].add(x)
            for size in range(1, 4):
                tally[size, check(graph, ranks, size)] += 1
    # Three nontrivial two-winner stars in reverse priority order.
    assert check({6: {0, 1}, 7: {2, 3}, 8: {4, 5}},
                 [7, 8, 4, 5, 1, 2, 9, 6, 3], 2, 6) == 3
    print(sum(tally.values()), sorted(tally.items()))
