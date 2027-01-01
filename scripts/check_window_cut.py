"""Small rank-oracle checks of the extremal cut and live median algorithm.

The tester uses explicit scans and sorts in place of batched extrema and
linear selection. It checks answers and the charging argument, not runtime.
"""
from itertools import product
from random import Random
from collections import Counter
from check_batch_repair import scan, vamos
from check_boundary import greedy


def cells(order, depth):
    if depth == 0 or len(order) <= 1:
        yield order
    else:
        mid = len(order)//2
        yield from cells(order[:mid], depth-1)
        yield from cells(order[mid:], depth-1)


def test(rank, order, guess, stats, exhaustive=False):
    E = set(order)
    G = scan(rank, set(), order)
    n = len(E)
    stats['instances'] += 1

    def freeze(active):
        fixed = G-active
        return fixed | scan(rank, fixed, [x for x in guess if x in active])

    def gap(w, i):
        left, right = set(w[:i]), set(w[i:])
        cross = (G & left) | (right-G)
        loss = len(G & left)-len(freeze(cross) & left)
        if exhaustive:
            for bits in product((0,1), repeat=len(w)):
                active = {x for x, bit in zip(w, bits) if bit}
                assert len(freeze(active) & left) + loss >= len(G & left)
                stats['cut checks'] += 1
        return loss

    price = {}
    for s in range(n.bit_length()+1):
        for w in cells(order, s):
            costs = [gap(w,i) for i in range(len(w)+1)]
            for i,x in enumerate(w):
                if max(costs[i:i+2]) <= s:
                    price.setdefault(x,s)
    fixed = set()
    live = E.copy()
    t = 1
    while live:
        next_live = set()
        earlier = fixed.copy()
        for group in cells([x for x in order if x in live], 2*t):
            block = set(group)
            base = scan(rank, earlier, [x for x in guess if x in block])
            assert base == freeze(block) & block
            for _ in range(t):
                replacements = {}
                for row in group:
                    if row in base:
                        x = next(y for y in group if y == row or
                                 (y not in base and rank(earlier | (base-{row}) | {y})
                                  == rank(earlier | base)))
                        replacements[x] = row
                base = (base-set(replacements.values())) | set(replacements)
                assert rank(earlier | base) == rank(earlier)+len(base)
            active = set()
            for i,x in enumerate(group):
                if x in base:
                    for y in set(group[:i])-base:
                        if rank(earlier | (base-{x}) | {y}) == rank(earlier | base):
                            active.update([x,y])
            assert (base ^ (G & block)) <= active
            if any(block <= set(w) for w in cells(order,t)):
                assert all(price[x] > t for x in active)
            next_live.update(active)
            fixed.update(base-active)
            earlier.update(block)
        assert len([x for x in next_live if price[x] <= t])*2**t <= 2*n
        live = next_live
        stats['phases'] += 1
        t *= 2
    assert fixed == G


if __name__ == '__main__':
    rng = Random(9713)
    stats = Counter()
    for i in range(240):
        n = 8 if i < 24 else 6 if i < 120 else 24
        cols = [rng.randrange(1 << (n//2)) for _ in range(n)]
        order = rng.sample(range(n), n)
        guess = rng.sample(range(n), n)
        test(vamos if i < 24 else lambda s: len(greedy(cols, (), s)),
             order, guess, stats, exhaustive=i < 120)
    # Shift the quota away from the dyadic boundaries.
    for n in (64,128,256,512):
        order = list(range(n))
        test(lambda s: min(len(s),n//3), order, order[::-1], stats)
    # Interleaved parallel pairs leave a dense active set in each bucket.
    for n in (96,384,768):
        order = list(range(n))
        test(lambda s: len({(x//12,x%6) for x in s}), order, order[::-1], stats)
    assert stats['phases'] > stats['instances']
    print(stats)
