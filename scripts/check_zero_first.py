"""Compare the cell minors with the stable order and check exchange batches."""
from functools import cache
from itertools import combinations, groupby
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy


def batches(rank, x, y, masks):
    d = len(y)

    @cache
    def assign(a, b, bits):
        if not a:
            return True
        pivot = min(a)
        for i in bits:
            if pivot not in masks[i]:
                continue
            arrivals = (a & masks[i]) - {pivot}
            departures = b - masks[i]
            for j in range(min(len(arrivals)+1, len(departures))):
                for add in combinations(arrivals, j):
                    u = frozenset(add) | {pivot}
                    for drop in combinations(departures, j+1):
                        v = frozenset(drop)
                        if rank((y-v) | u) == d and assign(a-u, b-v, bits-{i}):
                            return True
        return False

    return assign(frozenset(x), frozenset(y), frozenset(range(len(masks))))


def check(rank, order, masks):
    codes = {x: tuple(x in a for a in masks) for x in order}
    key = lambda x: (-sum(codes[x]), codes[x])
    sorted_order = sorted(order, key=key)
    g = scan(rank, set(), order)
    h = scan(rank, set(), sorted_order)
    assert len(g-h) <= sum(rank(a)-len(a & g) for a in masks)
    prev, answer = set(), set()
    for c, items in groupby(sorted_order, key=codes.get):
        cell = set(items)
        answer |= scan(rank, prev, [x for x in order if x in cell])
        prev |= cell
    assert answer == h
    if len(set(map(sum, codes.values()))) == 1:
        frozen = g & h
        assert batches(lambda a: rank(a | frozen)-len(frozen), g-h, h-g, masks)
        return len(g-h)
    return 0


if __name__ == '__main__':
    rng = Random(890)
    exchanged = 0
    for t in range(5000):
        n = 8 if t % 2 else rng.randint(4, 16)
        cols = [rng.getrandbits(n//2) for _ in range(n)]
        rank = vamos if t % 2 else lambda a: len(greedy(cols, (), a))
        order = rng.sample(range(n), n)
        k = rng.randrange(10)
        j = rng.randrange(k+1)
        codes = [rng.sample(range(k), j if t % 4 < 2 else rng.randrange(k+1))
                 for _ in order]
        masks = [{x for x in order if i in codes[x]} for i in range(k)]
        exchanged += check(rank, order, masks)
    print('5000 instances passed,', exchanged, 'batch exchanges by element')
