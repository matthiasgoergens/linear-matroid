"""Simulate filtered claims using nested samples and exact rank tests.

We use the actual order to construct and check levels, and direct gate
maxima. This tests the deletion and witness logic, not the comparison cost.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from random import Random

from check_gate_tail import greedy


def levels(up, price, rng):
    active = set(up)
    images = []
    while active:
        images.append({z: min(up[z] & active, key=price.get, default=None)
                       for z in up})
        active = set(rng.sample(sorted(active), len(active)//2))
    blocks = defaultdict(set)
    for z, successors in up.items():
        seq = [price.get(a[z], len(up)) for a in images]
        assert seq[0] == price[z] and seq == sorted(seq)
        for y in successors:
            j = max(i for i, p in enumerate(seq) if p <= price[y])
            blocks[z, j].add(y)
    keys = {(z, j): price[images[j][z]] for z, j in blocks}
    for b in blocks:
        assert keys[b] <= min(map(price.get, blocks[b]))
    return blocks, keys, len(images)


def trial(columns, order, edges, rng, stats):
    n = len(order)
    price = {x: i for i, x in enumerate(order)}
    ground = frozenset(order)
    up = {x: {x} for x in order}
    for x in reversed(order):
        for y in edges[x]:
            assert price[x] < price[y]
            up[x].update(up[y])
    blocks, keys, height = levels(up, price, rng)
    optimum = greedy(columns, order, ground)

    @lru_cache(None)
    def rank(pool):
        return len(greedy(columns, order, pool))

    # A row contains a gate price, outstanding endpoints and original
    # endpoint tuple. A price of n stands for the empty gate.
    menu = defaultdict(list)
    for x in order:
        feasible = [z for z in range(n) if x not in up[z]]
        for d in (1, 2, 3):
            for zs in combinations(feasible, d):
                pool = ground.difference(up[x], *(up[z] for z in zs))
                if rank(pool | {x}) > rank(pool):
                    ids = frozenset(zs)
                    menu[x].append((n, ids, zs))
                    stats['claims'] += 1

    def passing(x, rows):
        return [zs for g, ids, zs in rows if g > price[x]
                and all(price[z] > price[x] for z in ids)]

    covered = {x for x in menu if passing(x, menu[x])}
    assert covered <= optimum
    deleted = set()
    for i in reversed(range(height)):
        live = list(range(n))
        filters = [{b for b in live if rng.randrange(2)} for _ in range(12)]
        marks = {b for b in live if rng.randrange(4) == 0}
        deleted.update(*(blocks[z, j] for z in marks for j in range(i+1)))
        for x, rows in menu.items():
            before = passing(x, rows)
            keep = {}
            for sample in filters:
                best = max((r for r in rows if r[1] <= sample),
                           key=lambda r: r[0], default=None)
                if best is not None:
                    keep[best[2]] = best
                    stats['finite gate selections'] += best[0] < n
            if before:
                stats[f'passing at {i}'] += 1
                stats[f'filter losses at {i}'] += not passing(x, keep.values())
            after = []
            for g, ids, zs in keep.values():
                rem = ids - marks
                gate = min([g] + [keys[z, i] for z in rem if (z, i) in keys])
                tail = rem if i else frozenset()
                if gate > price[x]:
                    residual = set().union(*(blocks[z, j] for z in tail for j in range(i)))
                    earlier = {y for z in zs for y in up[z] if price[y] < price[x]}
                    assert earlier <= deleted | residual
                after.append((gate, tail, zs))
            passed = passing(x, after)
            assert set(passing(x, keep.values())) <= set(passed)
            if before:
                stats[f'net losses at {i}'] += not passed
                stats['witness changes'] += bool(passed) and before[0] not in passed
            menu[x] = after

    assert all(not ids for rows in menu.values() for _, ids, _ in rows)
    yes = {x for x, rows in menu.items() if any(g > price[x] for g, _, _ in rows)}
    new = greedy(columns, order, ground - deleted)
    assert yes - deleted <= new
    assert optimum - deleted <= new
    assert len(new - optimum) <= len(deleted & optimum)
    stats['promoted false positives'] += len(yes - deleted - optimum)
    stats['missed covered'] += len(covered - yes)
    stats['instances'] += 1


def main():
    rng, stats = Random(471917), Counter()
    for _ in range(450):
        n = rng.randint(5, 12)
        dim = rng.randint(1, n)
        columns = [rng.getrandbits(dim) for _ in range(n)]
        order = rng.sample(range(n), n)
        edges = {x: [y for y in order[i+1:] if rng.randrange(n) < 3]
                 for i, x in enumerate(order)}
        trial(columns, order, edges, rng, stats)
    assert all(stats[k] for k in ('witness changes', 'finite gate selections',
                                  'promoted false positives', 'missed covered'))
    print(dict(sorted(stats.items())))


if __name__ == '__main__':
    main()
