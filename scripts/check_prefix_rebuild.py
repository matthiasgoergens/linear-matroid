"""Exercise prefix rebuilds on binary matroids. Every child shuffles its
public domain afresh. Check every intermediate local certificate."""
from itertools import permutations, product
from random import Random
from check_release_screen import greedy
from check_gap_replay import span

rng = Random(526)
stats = dict(rebuild=0, nested=0, excess=0, discarded=0)


def check(cols, order, rows, groups, cap, shuffle=True):
    cheap = {y: rows.intersection(order[:i]) for i, y in enumerate(order)}

    def wins(c, v):
        return greedy(cols, order, c, rows | v) & v

    def fails(c, h, y):
        return cols[y] not in span(cols, c | h | cheap[y])

    def solve(domain, c, group, k, j, depth):
        d = len(wins(c, group))
        assert d <= k and group <= set(domain)
        if not group or not k:
            assert not any(fails(c, set(), y) for y in group)
            return set(), 0
        if shuffle:
            domain = rng.sample(domain, len(domain))
        mid = len(domain)//2
        seen = group.intersection(domain[:mid])
        h, extra = solve(domain[:mid], c, seen, k, j+1, depth)
        used = 0
        for i in range(mid, len(domain)):
            y = domain[i]
            if y not in group:
                continue
            if fails(c, h, y):
                elected = wins(c, seen | {y})
                assert y in elected and len(elected) <= d
                if len(domain) > 1 and used < cap+j:
                    assert wins(c | {y}, seen) == elected - {y}
                    used += 1
                    stats['rebuild'] += 1
                    stats['nested'] += int(depth > 0)
                    child, loss = solve(domain, c | {y}, seen, k-1, j, depth+1)
                    stats['discarded'] += len(h - child)
                    h = child | {y}
                    extra += loss
                else:
                    h.add(y)
                    if len(domain) > 1:
                        stats['excess'] += 1
                        extra += 1
            seen.add(y)
            assert all(not fails(c, h, z) for z in seen)
            assert len(h) <= len(wins(c, seen)) + extra
        return h, extra

    outside = set(order) - rows
    seeds = set()
    for g in groups:
        h, _ = solve(sorted(outside), set(), g, len(wins(set(), g)), 0, 0)
        seeds |= h
    assert all(not fails(set(), seeds, z) for z in outside)
    assert len(rows & greedy(cols, order, set(), set(order))) >= len(rows) - len(seeds)


if __name__ == '__main__':
    for extra in product(range(4), repeat=3):
        for order in permutations(range(5)):
            check([1, 2, *extra], order, {0, 1}, [{2, 3, 4}], 2, False)
    for _ in range(1000):
        cols = [1 << i for i in range(6)] + [rng.randrange(64) for _ in range(12)]
        groups = [set(range(6, 18, 2)), set(range(7, 18, 2))]
        check(cols, rng.sample(range(18), 18), set(range(6)), groups, rng.randrange(4))
    assert min(stats.values()) > 0
    print('7680 exhaustive and 1000 random inputs:', stats)
