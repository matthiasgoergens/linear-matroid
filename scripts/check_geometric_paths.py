"""Test the private-row shortcut with the actual two-forest prototype."""
from collections import Counter
from itertools import permutations, product
from random import Random

from check_batch_repair import scan, vamos
from check_circuit_birth import binary
from predecessor_forest import compress


def check(rank, rows, order, rng, counts):
    weight = {x: i for i, x in enumerate(order)}
    outside = set(order) - rows
    support = {x: {b for b in rows if rank(rows - {b} | {x}) == len(rows)}
               for x in outside}
    active = {x: {b for b in support[x] if weight[x] < weight[b]}
              for x in outside}
    private = {b for b in rows if sum(b in a for a in active.values()) <= 1}
    if any(len(a - private) > 2 for a in active.values()):
        counts['outside promise'] += 1
        return
    chosen = {x: max(a & private, key=weight.get)
              for x, a in active.items() if a & private}
    winners = set(chosen)
    remaining = rows - set(chosen.values())
    earlier = {b: set() for b in rows}
    for x, a in active.items():
        if x in winners:
            b = chosen[x]
            earlier[b] = (support[x] - a) | ((a & private) - {b})
        else:
            earlier[x] = support[x] - a
    assert all(weight[y] < weight[x] for x in earlier for y in earlier[x])
    result = compress(lambda s: rank(s | winners) - len(winners),
                      remaining, earlier, lambda i, j: weight[i] < weight[j], rng)
    assert result is not None and winners | result == scan(rank, set(), order)
    counts['solves'] += 1
    counts['multiple private neighbours'] += any(len(a & private) > 1 for a in active.values())
    counts['ordinary two-endpoint test exceeded'] += any(len(a) > 2 for a in active.values())


def main():
    counts = Counter()
    rng = Random(318)
    for columns in product(range(8), repeat=2):
        rank = binary([1, 2, 4, *columns])
        for order in permutations(range(5)):
            check(rank, {0, 1, 2}, order, rng, counts)
    for _ in range(3000):
        order = rng.sample(range(8), 8)
        rows = scan(vamos, set(), rng.sample(range(8), 8))
        check(vamos, rows, order, rng, counts)
    for _ in range(5000):
        r = rng.randrange(4, 10)
        cols = [1 << i for i in range(r)] + [rng.randrange(1 << r) for _ in range(r)]
        check(binary(cols), set(range(r)), rng.sample(range(2*r), 2*r), rng, counts)
    print(counts)


if __name__ == '__main__':
    main()
