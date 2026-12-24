"""Check rank savings and the stable signature algorithm."""
from itertools import groupby, product
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy


def check(rank, p, masks):
    k = len(masks)
    e = set(p)
    code = {x: tuple(x in a for a in masks) for x in p}
    weight = lambda x: sum(code[x])
    levels = [{x for x in p if weight(x) >= j} for j in range(k+2)]
    g = scan(rank, set(), p)
    slack = lambda s: rank(s)-len(s & g)
    load = sum(map(slack, masks))
    chain = sum(map(slack, levels))
    saving = load-chain
    assert saving == sum(map(rank, masks))-sum(map(rank, levels[1:]))
    assert saving >= 0
    costs = []
    for a in masks:
        c = sum(rank(t | (d & a))+rank(t | (d-a))-rank(t)-rank(d)
                for d, t in zip(levels, levels[1:]))
        assert 0 <= c <= saving
        costs.append(c)
    order = sorted(p, key=weight, reverse=True)
    h = scan(rank, set(), order)
    assert len(g-h) <= chain
    budget = chain
    for i in sorted(range(k), key=costs.__getitem__)[:-1]:
        order.sort(key=lambda x: (weight(x), code[x][i]), reverse=True)
        new = scan(rank, set(), order)
        assert len(h-new) <= costs[i]
        budget += costs[i]
        h = new
    assert len(g-h) <= budget <= chain+(k-1)*saving
    # Recompute independently by the prescribed minors.
    answer, prev, seen = set(), set(), set()
    for c, cell in groupby(order, key=code.__getitem__):
        assert c not in seen
        seen.add(c)
        local = [x for x in p if code[x] == c]
        assert list(cell) == local
        answer |= scan(rank, prev, local)
        prev.update(local)
    assert answer == h
    return int(len(g-h) > load)


if __name__ == '__main__':
    rng = Random(314)
    total = exceptions = 0
    for p in (list(range(4)),):
        for cols in ([1, 1, 2, 2], [1, 2, 3, 1], [1, 2, 4, 7]):
            for codes in product(range(8), repeat=4):
                masks = [{x for x in p if codes[x] >> i & 1} for i in range(3)]
                exceptions += check(lambda s: len(greedy(cols, (), s)), p, masks)
                total += 1
    for t in range(3000):
        n = 8 if t%2 else rng.randrange(4, 22)
        cols = [rng.getrandbits(n//2) for _ in range(n)]
        rank = vamos if t%2 else lambda s: len(greedy(cols, (), s))
        p = rng.sample(range(n), n)
        masks = [{x for x in p if rng.randrange(2)} for _ in range(rng.randint(1, 7))]
        exceptions += check(rank, p, masks)
        total += 1
    print(total, 'cases passed. Cases exceeding the conjectured additive bound:', exceptions)
