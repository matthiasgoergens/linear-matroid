"""Check prefix ranks, routing and pool repair on small laminar trees."""
from itertools import product
from random import Random


def solve(tree, allowed, key):
    if isinstance(tree, int):
        return {tree} & allowed
    cap, children = tree
    pool = set().union(*(solve(t, allowed, key) for t in children))
    return set(sorted(pool, key=key)[:cap])


def route(tree, draw, key, winners):
    if isinstance(tree, int):
        return [{tree}]
    cap, children = tree
    inputs = [b for t in children for b in route(t, draw, key, winners)]
    outputs = [set() for _ in range(2 * cap)]
    for b in inputs:
        outputs[draw(2 * cap)].update(b)
    leaves = set().union(*inputs)
    for x in winners & leaves:
        earlier = {y for y in leaves if key(y) < key(x)}
        rank_sum = sum(len(solve(t, earlier, key)) for t in children)
        touched = sum(bool(b & earlier) for b in inputs)
        assert touched <= 2 * rank_sum and rank_sum < cap
        assert sum(bool(b & earlier) for b in outputs) <= 2 * min(cap, rank_sum)
    return outputs


def trial(tree, draw, key, winners):
    return {min(b, key=key) for b in route(tree, draw, key, winners) if b}


def main():
    tree = (2, [(1, [0, 1]), (1, [2, 3])])
    key = lambda x: ([0, 1, 1, 0][x], x)
    winners = solve(tree, set(range(4)), key)
    counts = dict.fromkeys(winners, 0)
    total = 0
    for lower in product(range(2), repeat=4):
        for upper in product(range(4), repeat=4):
            stream = iter(lower + upper)
            for x in trial(tree, lambda n: next(stream), key, winners) & winners:
                counts[x] += 1
            total += 1
    assert winners == {0, 3} and min(counts.values()) * 16 >= total
    print(total, 'maps, winner nominations', counts)

    rng = Random(720)
    for _ in range(500):
        n = rng.randrange(2, 32)
        weights = [rng.randrange(5) for _ in range(n)]
        key = lambda x: (weights[x], x)
        items = set(range(n))
        forest = list(items)
        while len(forest) > 1:
            rng.shuffle(forest)
            k = rng.randint(2, min(5, len(forest)))
            forest = [(rng.randint(1, n), forest[:k])] + forest[k:]
        tree = forest[0]
        winners = solve(tree, items, key)
        tree = (len(winners), tree[1])
        pool = set()
        for j in range(5):
            pool |= trial(tree, rng.randrange, key, winners)
            chosen = solve(tree, pool, key)
            assert len(pool) <= 2 * len(winners) * (j + 1)
            assert winners & pool <= chosen
    print('passed 500 random quota trees')


if __name__ == '__main__':
    main()
