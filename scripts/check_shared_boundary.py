"""Check conditional quota tests using reachability in the original chains."""
from itertools import combinations, permutations


def build(b, k, both):
    rows = range(b)
    cols = range(k)
    kinds = "tu" if both else "t"
    chains = [[(s, a, i) for i in cols for s in kinds] for a in rows]
    for j in cols:
        column = [("d", i, j) for i in cols] if both else []
        column += [("x", a, j) for a in rows] + [("c", i, j) for i in cols]
        chains.append(column)
    groups = {}
    for i in cols:
        for s, copy in zip(kinds, "cd"):
            groups[s, i] = ({(s, a, i) for a in rows} |
                            {(copy, i, j) for j in cols},
                            b+i if s == "t" else i+2)
    return chains, groups


def relations(order):
    return {(x, y) for x, y in combinations(order, 2)}


def closure(edges):
    after = {v: set() for edge in edges for v in edge}
    for x, y in edges:
        after[x].add(y)
    for x in after:
        for y in after:
            if x in after[y]:
                after[y].update(after[x])
    assert all(x not in seen for x, seen in after.items())
    return after


def check(b, k, both):
    chains, groups = build(b, k, both)
    edges = set().union(*map(relations, chains))
    count = 0
    for a in range(b):
        keys = [("x", a, j) for j in range(k)]
        targets = chains[a]
        for positions in combinations(range(k+len(targets)), k):
            for p in permutations(keys):
                ks, ts = iter(p), iter(targets)
                row = [next(ks if i in positions else ts)
                       for i in range(k+len(targets))]
                after = closure(edges | relations(row))
                for target in targets:
                    s, _, i = target
                    group, quota = groups[s, i]
                    earlier = sum(row.index(x) < row.index(target) for x in keys)
                    # Extremal legal prefixes are all non-successors except
                    # the target itself, and all strict predecessors.
                    if s == "t":
                        maximum = len(group - after[target] - {target})
                        assert (maximum >= quota) == (earlier >= i+1)
                    else:
                        minimum = sum(target in after[y] for y in group)
                        assert (minimum < quota) == (earlier <= i+1)
                    count += 1
    return count


def choices(k):
    # On the intersection of two hard orders, find a position where
    # neither direction is certified even using *all* shared comparisons.
    chains, _ = build(1, k, True)
    orders = []
    for p in permutations(range(k)):
        order = []
        for i, j in enumerate(p):
            order.extend([("x", 0, j), *chains[0][2*i:2*i+2]])
        orders.append(relations(order))
    for p, q in combinations(orders, 2):
        shared = p & q
        assert any(sum((("x", 0, j), ("t", 0, i)) in shared for j in range(k)) < i+1
                   and sum((("u", 0, i), ("x", 0, j)) in shared for j in range(k)) < k-i-1
                   for i in range(k))
    return len(orders)*(len(orders)-1)//2


if __name__ == "__main__":
    print("endpoint tests", sum(check(b, k, both) for b in (2, 3, 4)
                                for k in (1, 2, 3) for both in (False, True)))
    print("hard row pairs", choices(5))
