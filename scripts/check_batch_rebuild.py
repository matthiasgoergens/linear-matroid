"""Check cover-dependent misses and recursive batch contraction.
Use all sample outcomes for the tilted moment on small binary orders."""
from fractions import Fraction as F
from itertools import permutations, product
from random import Random
from check_release_screen import greedy, subsets
from check_gap_replay import span

rng = Random(7103)


def checked(cols, rows, order):
    outside = set(order)-rows
    cheaper = {x: set(order[:order.index(x)]) for x in outside}
    j = greedy(cols, order, set(), set(order)) & outside
    worst = F(0)
    for s in subsets(outside):
        best = F(1)
        for h in subsets(s):
            miss = {x for x in outside if cols[x] not in span(cols, h | (cheaper[x] & rows))}
            if s & miss:
                continue
            b = j & miss
            forced = j-b
            for x in miss:
                assert cols[x] not in span(cols, (s | forced | rows) & cheaper[x])
            best = max(best, F(5, 4)**len(miss) / 4**len(b))
        worst += best
    assert worst <= 2**len(outside)*F(3, 2)**len(j)


def recurse(cols, rows, order, geometric):
    outside = set(order)-rows
    cheaper = {x: rows.intersection(order[:order.index(x)]) for x in outside}
    stats = [0, 0, 0]

    def solve(c, v, depth):
        j = greedy(cols, order, c, rows | v) & v
        if not depth or not v:
            return j
        h = None
        contracted = set(c)
        trial = 0
        while True:
            trial += 1
            active = v-contracted
            true = greedy(cols, order, contracted, rows | active) & active
            s = {x for x in active if rng.randrange(3) == 0}
            seed = solve(contracted, s, depth-1)
            hits = {x for x in active if cols[x] not in
                    span(cols, contracted | seed | cheaper[x])}
            assert not s & hits
            assert not hits or hits & true
            assert all(cols[x] not in span(cols, contracted | cheaper[x] |
                       {z for z in s | (true-hits) if order.index(z) < order.index(x)})
                       for x in hits)
            contracted = contracted | hits
            rest = greedy(cols, order, contracted, rows | (v-contracted)) & v
            assert rest <= true-hits
            candidate = (contracted-c) | seed
            assert all(cols[x] in span(cols, c | candidate | cheaper[x]) for x in v)
            stats[0] += int(len(hits) > 1)
            stats[1] += len(hits-true)
            if geometric and rng.randrange(2):
                return candidate
            if h is None or len(candidate) < len(h):
                stats[2] += int(h is not None)
                h = candidate
            if not geometric and trial == 3:
                return h

    solve(set(), outside, 3)
    return stats


if __name__ == '__main__':
    for extra in product(range(4), repeat=3):
        for order in permutations(range(5)):
            checked([1, 2, *extra], {0, 1}, order)
    print('7680 orders with all submasks and sample outcomes passed')
    runs = [recurse([1 << i for i in range(6)] + [rng.randrange(64) for _ in range(12)],
                    set(range(6)), rng.sample(range(18), 18), i % 2) for i in range(1200)]
    totals = [sum(col) for col in zip(*runs)]
    print('600 geometric and 600 fixed recursions. Multi-hit batches, losers contracted, improvements:', totals)
    assert min(totals) > 0
