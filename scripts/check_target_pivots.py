"""Check target-specific pivots against greedy and initial component ranks."""
from functools import lru_cache
from random import Random

from check_tight_lift import matroids, orders, sets


def greedy(rank, order):
    chosen = 0
    for x in order:
        if rank(chosen | x) > rank(chosen):
            chosen |= x
    return chosen


def check(rank, order, base):
    goal = greedy(rank, order)
    r = base.bit_count()
    assert rank(base) == r == goal.bit_count()
    total = longest = 0
    for pos, b in enumerate(order):
        if not b & base:
            continue
        total += 1
        # Compute just the component of b at its own cut in the initial graph.
        adj = {x: set() for x in order}
        for j in order[pos:]:
            if j & base:
                for y in order[:pos]:
                    if not y & base and rank(base ^ j ^ y) == r:
                        adj[j].add(y)
                        adj[y].add(j)
        component = {b}
        todo = [b]
        while todo:
            z = todo.pop()
            for x in adj[z] - component:
                component.add(x)
                todo.append(x)
        rows = sum(component) & base
        cols = sum(component) ^ rows
        fixed = base ^ rows
        budget = rank(fixed | cols) - fixed.bit_count()

        current = base
        swaps = 0
        while True:
            y = next((x for x in order if not x & current
                      and rank(current ^ b ^ x) == r), None)
            if y is None or order.index(y) > pos:
                assert goal & b
                break
            j = next(x for x in reversed(order)
                     if x & current and rank(current ^ x ^ y) == r)
            assert y & goal and not j & goal
            assert cols & y and rows & j
            current ^= y ^ j
            swaps += 1
            assert swaps <= budget  # Includes a terminal swap dropping b.
            if j == b:
                assert not goal & b
                break
        longest = max(longest, swaps)
    return total, longest


def exhaustive():
    instances = queries = longest = 0
    for bases in matroids():
        ranks = [max((s & a).bit_count() for a in bases) for s in sets]
        for order in orders:
            for base in bases:
                count, depth = check(ranks.__getitem__, order, base)
                instances += 1
                queries += count
                longest = max(longest, depth)
    print(instances, 'four-label instances,', queries, 'targets, max swaps', longest)


def binary_rank(vectors):
    @lru_cache(maxsize=None)
    def rank(mask):
        pivots = {}
        while mask:
            x = mask & -mask
            mask ^= x
            v = vectors[x]
            while v:
                k = v.bit_length()
                if k not in pivots:
                    pivots[k] = v
                    break
                v ^= pivots[k]
        return len(pivots)

    return rank


def random_binary():
    rng = Random(809)
    queries = longest = 0
    instances = 1200
    for _ in range(instances):
        n = rng.randrange(5, 28)
        r = rng.randrange(1, n)
        order = [1 << i for i in range(n)]
        vectors = {x: x if i < r else rng.getrandbits(r)
                   for i, x in enumerate(order)}
        rank = binary_rank(vectors)
        rng.shuffle(order)
        base = greedy(rank, order)
        rng.shuffle(order)
        count, depth = check(rank, order, base)
        queries += count
        longest = max(longest, depth)
    print(instances, 'binary instances,', queries, 'targets, max swaps', longest)


if __name__ == '__main__':
    exhaustive()
    random_binary()
