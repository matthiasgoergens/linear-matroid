"""Check the six transversal presentations and all 8! optimal answers."""
from itertools import combinations, permutations

pairs = list(combinations(range(4), 2))


def presentation(flip):
    # Legs are edges of a resource graph. Two slots per edge.
    if flip == (2, 3):
        return [(0, i+1) for i in range(4)]
    if flip == (0, 1):
        return [(0, 1), (2, 3), (0, 2), (1, 3)]
    a, c = flip
    edges = [None]*4
    edges[a], edges[1-a], edges[5-c], edges[c] = (0, 1), (0, 2), (0, 3), (2, 4)
    return edges


def fits(edges, slots, used=frozenset()):
    return not slots or any(
        j not in used and fits(edges, slots[1:], used | {j})
        for j in edges[slots[0]//2])


def mask(pair):
    return frozenset(x for i in pair for x in (2*i, 2*i+1))


def solve(order, banned):
    return frozenset(order[:3]+(order[4 if frozenset(order[:4]) in banned else 3],))


def check():
    target = {mask(p) for p in pairs[:-1]}
    proxies = {}
    for flip in pairs:
        edges = presentation(flip)
        banned = {frozenset(s) for s in combinations(range(8), 4) if not fits(edges, s)}
        assert banned == target ^ {mask(flip)}
        assert all(fits(edges, s) for s in combinations(range(8), 3))
        proxies[flip] = banned
    total = tight = 0
    for order in permutations(range(8)):
        goal = solve(order, target)
        errors = [len(goal ^ solve(order, b)) for b in proxies.values()]
        assert sum(errors) <= 2
        tight += sum(errors) == 2
        chosen = (2, 3) if order.index(0) < order.index(4) else (0, 1)
        assert goal == solve(order, proxies[chosen])
        total += 1
    print(total, "orders,", tight, "attain the worst average")


if __name__ == '__main__':
    check()
