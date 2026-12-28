"""Check tree bottlenecks and external searches against all pairs."""
from itertools import combinations, permutations, product
from random import Random

from table_route import build


def check(rows, n, order, rng, divisor):
    weights = {c: i for i, c in enumerate(order)}
    ids = list({tuple(rows[i]): i for i in range(n)}.values())
    least = lambda batch: [min(s, key=weights.get) for s in batch]
    greatest = lambda batch: [max(s, key=weights.get) for s in batch]
    tree, search = build(rows, ids, order, least, greatest, rng, divisor)
    adj = {x: [] for x in ids}
    assert len(tree) == len(ids) - 1
    for x, y, c in tree:
        adj[x].append((y, weights[c]))
        adj[y].append((x, weights[c]))

    def d(x, y):
        return next((i for i, c in enumerate(order) if rows[x][c] != rows[y][c]), len(order))

    for x in ids:
        todo = [(x, len(order))]
        seen = set()
        while todo:
            a, k = todo.pop()
            assert a not in seen and k == d(x, a)
            seen.add(a)
            todo.extend((b, min(k, j)) for b, j in adj[a] if b not in seen)
        assert len(seen) == len(ids)
    ans = search(range(len(rows)))
    for x in range(len(rows)):
        assert ans[x] in ids and d(x, ans[x]) == max(d(x, a) for a in ids)


if __name__ == '__main__':
    rng = Random(87604)
    cube = list(product(range(2), repeat=3))
    for mask in range(1, 256):
        sample = [v for i, v in enumerate(cube) if mask & (1 << i)]
        for order in permutations(range(3)):
            check(sample + cube, len(sample), order, rng, 2)
    for _ in range(1000):
        n = rng.randint(1, 55)
        m = rng.randint(1, 20)
        rows = [[rng.randrange(rng.choice([2, 3, 4])) for _ in range(m)] for _ in range(n+12)]
        check(rows, n, rng.sample(range(m), m), rng, rng.choice([2, 3, 16]))
    print('passed 1530 cube instances and 1000 random tables')


def projections():
    from check_pair_tower import families, E, SUB
    from check_batch_repair import scan
    from table_route import projected_union, projected_batch
    rng = Random(916)
    batch_rng = Random(6603)

    def check_batch(jobs):
        order = batch_rng.sample(list(E), len(E))
        least = lambda batch: [min(s, key=order.index) for s in batch]
        greatest = lambda batch: [max(s, key=order.index) for s in batch]
        answer = projected_batch(jobs, least, greatest, batch_rng)
        for (oracle, basis, available), reported in zip(jobs, answer, strict=True):
            seq = [x for x in order if x in available]
            assert reported == set().union(*(scan(oracle, basis-set(j), seq)
                                             for size in (1, 2)
                                             for j in combinations(basis, size)))

    count = batches = 0
    jobs = []
    for bases in families():
        rank = {s: max(len(s & b) for b in bases) for s in SUB}.__getitem__
        jobs.append((rank, batch_rng.choice(bases), batch_rng.choice(SUB)))
        if len(jobs) == 64:
            check_batch(jobs)
            jobs.clear()
            batches += 1
        for b in bases:
            for candidates in (E-b, E):
                order = rng.sample(list(candidates), len(candidates))
                least = lambda batch: [min(s, key=order.index) for s in batch]
                greatest = lambda batch: [max(s, key=order.index) for s in batch]
                actual = projected_union(rank, b, candidates, least, greatest, rng)
                expect = set().union(*(scan(rank, b-set(j), order)
                                       for size in (1, 2) for j in combinations(b, size)))
                assert actual == expect
                if candidates == E:
                    assert actual <= scan(rank, frozenset(), order)
                count += 1
    if jobs:
        check_batch(jobs)
        batches += 1
    print('passed', count, 'abstract projection unions and', batches, 'tagged batches')


if __name__ == '__main__':
    projections()
