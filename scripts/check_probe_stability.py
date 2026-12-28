"""Exact checks using all priority permutations and mean uniform order statistics."""
from itertools import combinations, permutations
from math import factorial
from random import Random
from check_batch_repair import vamos
from check_boundary import greedy


def check(rank, n, ends):
    # The slice bases are the bases tight on every block prefix.
    labels = tuple(range(n))
    r = rank(set(labels))
    bases = [frozenset(b) for b in combinations(labels, r) if rank(set(b)) == r]
    cuts = [(set(range(i)), rank(set(range(i)))) for i in ends]
    face = [b for b in bases if all(len(b & a) == t for a, t in cuts)]
    assert face
    lost = gap = 0
    for order in permutations(labels):
        score = dict(zip(order, range(n, 0, -1)))
        value = lambda b: sum(score[x] for x in b)
        # All maximisers are unique by the greedy theorem.
        best = max(bases, key=value)
        local = max(face, key=value)
        lost += len(best - local)
        gap += value(best) - value(local)
    # Divide totals by n!, and scores by n+1.
    assert lost**2 * (n+1) <= 4*n*gap*factorial(n)
    return factorial(n)


def cascade(m):
    cols = [1]
    for j in range(2, m+1):
        cols.extend([1 << (j-1), (1 << j)-1])
    order = [2*m-3, 2*m-2]
    for j in reversed(range(2, m)):
        order.extend([2*j-2, 2*j-3])
    order.append(0)
    global_basis = set(greedy(cols, (), order))
    blocks = [[0]] + [[2*j-3, 2*j-2] for j in range(2, m+1)]
    local_basis = {min(pair, key=order.index) for pair in blocks}
    assert sum(global_basis.isdisjoint(pair) for pair in blocks) == 1
    assert len(global_basis - local_basis) == m-1


if __name__ == '__main__':
    rng = Random(42)
    total = check(vamos, 8, (2, 5, 7))
    for _ in range(24):
        cols = [rng.randrange(16) for _ in range(6)]
        total += check(lambda a: len(greedy(cols, (), a)), 6, rng.sample(range(1, 6), 3))
    for m in range(2, 41):
        cascade(m)
    print(total, 'orders with binary and Vámos splits, 39 cascades')
