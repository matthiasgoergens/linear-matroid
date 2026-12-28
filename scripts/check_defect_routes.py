"""Test the two-layer routing theorem by enumeration, without max flow."""
from itertools import combinations, permutations, product
from random import Random

from check_batch_repair import scan, vamos
from check_circuit_birth import binary
from check_split_routes import greedy, match


def check(rank, E, Y, G, support):
    X = E-Y
    # For a fixed ideal of the winner poset, take the largest possible
    # set of compatible outsiders. Equal neighbourhoods form a single block.
    hood = {y: frozenset(x for x in X if y in support[x]) for y in Y}
    tokens, retained = [], set()
    for h in set(hood.values()):
        D = {y for y in Y if hood[y] == h}
        Z = (X-set(h)) | {y for y in Y if not hood[y] <= h}
        I = scan(rank, Z, sorted(D))
        retained.update(I)
        tokens.extend([h]*(len(D)-len(I)))
    # Route a displaced y to a distinct token and then to a distinct x.
    def route(lost, won, available):
        if not lost:
            return not won
        y = min(lost)
        return any(route(lost-{y}, won-{x}, available[:i]+available[i+1:])
                   for i, h in enumerate(available) if h <= hood[y] for x in won & h)
    assert route(Y-G, G-Y, tokens), (Y, G, tokens, hood)
    return retained, len(tokens)


def run(rank, order, Y, feasible):
    E = set(order)
    G = scan(rank, set(), order)
    support = {x: {y for y in Y if feasible((Y-{y}) | {x})} for x in E-Y}
    I, d = check(rank, E, Y, G, support)
    assert I <= scan(rank, set(), [x for x in order if x in I or x not in Y])
    return int(Y != G), int(0 < d < len(Y)), int(len(Y-G) == d > 0)


if __name__ == '__main__':
    cases = []
    for cols in product(range(8), repeat=2):
        A = (1, 2, 4, *cols)
        rank = binary(A)
        for order in permutations(range(5)):
            cases.append(run(rank, order, greedy(A, order, True),
                             lambda s: match(A, list(s))))
    # Nonrepresentable target, proxy obtained by relaxing a circuit-hyperplane.
    rng = Random(154)
    for order in permutations(range(8)):
        def relaxed(s):
            return 4 if s == {0, 1, 2, 3} else vamos(s)
        cases.append(run(vamos, order, scan(relaxed, set(), order), lambda s: relaxed(s) == 4))
    # Random unions of projections onto two row pairs.
    for _ in range(3000):
        A = (1, 2, 4, 8, *(rng.randrange(16) for _ in range(5)))
        rank = binary(A)
        order = rng.sample(range(9), 9)
        def feasible(s):
            for a, b in permutations(s, 2):
                if a > b:
                    continue
                if rank({a, b, 2, 3}) == rank((s-{a,b}) | {0, 1}) == 4:
                    return True
            return False
        Y = max((set(s) for s in combinations(order, 4)
                 if feasible(set(s))), key=lambda s: tuple(x in s for x in order))
        cases.append(run(rank, order, Y, feasible))
    for _ in range(3000):
        A = (1, 2, 4, 8, 16, *(rng.randrange(32) for _ in range(7)))
        order = rng.sample(range(len(A)), len(A))
        cases.append(run(binary(A), order, greedy(A, order, True),
                         lambda s: match(A, list(s))))
    print(len(cases), 'orders; errors, intermediate budgets, positive tight:',
          *map(sum, zip(*cases)))
