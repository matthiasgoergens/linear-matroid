"""Compare released and residual profiles by independent rank scans."""
from itertools import combinations, permutations
from collections import Counter
from random import Random
from check_rank_profile import profile, greedy, scan, vamos

stats = Counter()


def improving(rank, order, B, C):
    P = profile(rank, C, [x for x in order if x not in B],
                [b for b in reversed(order) if b in B])
    return {b:x for x,b in P if order.index(x) < order.index(b)}


def check(rank, order, B):
    old = improving(rank, order, B, set())
    G = scan(rank, set(), order)
    samples = {}
    for i in range(len(B)+1):
        for s in combinations(B, i):
            R = B-set(s)
            F = scan(rank, R, order)
            assert F <= G
            stats["releases with displaced winners"] += bool((set(s)-F) - old.keys())
            rem = [x for x in order if x not in F]
            new = improving(rank, rem, R, F)
            assert new.keys() == old.keys() & R
            for b,x in new.items():
                assert order.index(old[b]) <= order.index(x)
                stats['surviving rows'] += 1
                stats['strict moves'] += old[b] != x
            assert new == improving(rank, order, R | F, set())
            samples[frozenset(s)] = F, {x:b for b,x in new.items()}
            stats['releases'] += 1
    for s, (F, first) in samples.items():
        other, second = samples[frozenset(B-s)]
        A = B | F | other
        updated = scan(rank, set(), [x for x in order if x in A])
        combined = improving(rank, order, updated, set())
        for b,x in combined.items():
            assert order.index(b) <= min(order.index(first[x]), order.index(second[x]))
        stats['merges'] += 1


if __name__ == '__main__':
    for mask in range(64):
        cols = [1, 2, 4, mask & 7, mask >> 3]
        table = {frozenset(s): len(greedy(cols, (), s))
                 for i in range(6) for s in combinations(range(5), i)}
        for order in permutations(range(5)):
            check(lambda a: table[frozenset(a)], order, {0,1,2})
    rng = Random(241)
    for _ in range(1000):
        check(vamos, rng.sample(range(8),8), scan(vamos,set(),rng.sample(range(8),8)))
    print(stats)
