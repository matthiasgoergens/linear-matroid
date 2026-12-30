"""Check the prefix-to-row implication for every basis and chain on small inputs."""
from itertools import combinations, permutations
from random import Random

from check_batch_repair import vamos
from check_boundary import greedy


def check(n, rank, orders):
    ground = frozenset(range(n))
    ranks = {frozenset(s): rank(set(s)) for i in range(n + 1)
             for s in combinations(ground, i)}
    r = ranks[ground]
    bases = {s for s, q in ranks.items() if q == len(s) == r}
    rows = {b: {x: {y for y in ground-b if b-{x} | {y} in bases}
                for x in b} for b in bases}
    count = 0
    for order in orders:
        prefixes = [frozenset(order[:i]) for i in range(n+1)]
        for b in bases:
            filled = [p for p in prefixes if len(p & b) == ranks[p]]
            # Every possible consecutive pair of chosen tight cuts.
            for p, q in combinations(filled, 2):
                for x in (q-p) & b:
                    assert not (rows[b][x] & p)
                    assert rows[b][x] & prefixes[order.index(x)] <= q-p
                    count += 1
    return count


if __name__ == '__main__':
    rng = Random(951)
    count = check(8, vamos, [rng.sample(range(8), 8) for _ in range(120)])
    for _ in range(20):
        cols = [rng.randrange(8) for _ in range(6)]
        count += check(6, lambda s: len(greedy(cols, (), s)), permutations(range(6)))
    print(count, 'tight interval and row checks')
