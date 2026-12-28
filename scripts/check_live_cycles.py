"""Small exhaustive square tests for the live-cycle union and its error bound."""
from itertools import combinations, permutations, product
from random import Random
from check_batch_repair import scan, vamos
from check_circuit_birth import binary


def live_cycles(edges, pos):
    adj = {}
    for b, x in edges:
        adj.setdefault(b, set()).add(x)
        adj.setdefault(x, set()).add(b)

    def visit(path):
        for v in adj[path[-1]]:
            if v == path[0] and len(path) >= 4 and path[1] < path[-1]:
                rows, cols = set(path[::2]), set(path[1::2])
                if max(map(pos, cols)) < min(map(pos, rows)):
                    yield {(min(a, b), max(a, b))
                           for a, b in zip(path, path[1:] + path[:1])}
            elif v > path[0] and v not in path:
                yield from visit(path + [v])

    # Rows are numbered before all columns.
    for b in {b for b, _ in edges}:
        yield from visit([b])


def pieces(edges, cycles):
    owner = {e: {e} for e in edges}
    for cycle in cycles:
        group = set().union(*(owner[e] for e in cycle))
        while True:
            rows, cols = zip(*group)
            larger = set().union(*(owner[b, x] for b, x in edges if b in rows and x in cols))
            if larger == group:
                break
            group = larger
        for e in group:
            owner[e] = group
    return {e: min(s) for e, s in owner.items()}


def proxy(rank, B, order, owner):
    # Enumerate every full operand allocation via its local matchings.
    best = None
    for k in range(len(B)+1):
        for rows in combinations(B, k):
            for cols in permutations(set(order)-B, k):
                groups = {}
                for e in zip(rows, cols):
                    if e not in owner:
                        break
                    groups.setdefault(owner[e], []).append(e)
                else:
                    if all(rank((B-set(r)) | set(c)) == len(B)
                           for g in groups.values() for r, c in [zip(*g)]):
                        basis = (B-set(rows)) | set(cols)
                        score = tuple(x in basis for x in order)
                        if best is None or score > best[0]:
                            best = score, basis
    return best[1]


def check(rank, B, order):
    H = {(b, x) for b in B for x in set(order)-B
         if order.index(x) < order.index(b) and rank((B-{b}) | {x}) == len(B)}
    cycles = list(live_cycles(H, order.index))
    truth = scan(rank, set(), order)
    for k in (2, 4, len(order)):
        owner = pieces(H, [s for s in cycles if len(s) <= k])
        mixed = [set().union(*s) for s in cycles if len({owner[e] for e in s}) > 1]
        tau = next(t for t in range(len(B)+1) if any(
            all(s.intersection(mark) for s in mixed) for mark in combinations(order, t)))
        error = len(proxy(rank, B, order, owner) ^ truth)
        assert error <= 2*tau, (order, H, owner, error, tau)
        if k == 2:
            tight = error == 2*tau > 0
    return tight


if __name__ == '__main__':
    rng = Random(129)
    total = tight = 0
    for cols in product(range(8), repeat=3):
        rank = binary([1, 2, 4, *cols])
        for order in [list(range(3, 6))+list(range(3))] + [rng.sample(range(6), 6) for _ in range(8)]:
            tight += check(rank, set(range(3)), order)
            total += 1
    for _ in range(500):
        labels = rng.sample(range(8), 8)
        B = scan(vamos, set(), labels)
        labels = sorted(B) + sorted(set(labels)-B)
        tight += check(lambda s: vamos({labels[i] for i in s}), set(range(4)), rng.sample(range(8), 8))
        total += 1
    print(total, 'orders checked;', tight, 'positive tight singleton examples')
