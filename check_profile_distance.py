"""Exhaust Hall obstructions on small profiles, including imperfect pools."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from check_profile_thinning import improving, scan, greedy, vamos


def subsets(s):
    for k in range(len(s)+1):
        yield from map(frozenset, combinations(s,k))


def test(rank, order, rng, totals):
    E = set(order)
    rows = scan(rank, set(), rng.sample(order,len(order)))
    D = rows | {x for x in order if rng.randrange(2)}
    C = scan(rank, set(), [x for x in order if x in D])
    base = improving(rank, order, rows, set())
    after = improving(rank, order, C, set())
    other = scan(rank, set(), rng.sample(order,len(order)))
    target = improving(rank, order, other, set())
    cases = []
    for s in subsets(rows):
        miss = len(scan(rank,rows-s,order)-D)
        cases.append((s,miss))
    for selected in subsets(after):
        def hit(x,b):
            return any(order.index(x) <= order.index(after[y]) and
                       order.index(y) <= order.index(b) for y in selected)

        def neighbours(pairs):
            return {b for b,x in pairs.items() if hit(x,b)}

        def rejected(B):
            out = set()
            past = set()
            for b in order:
                if b in B:
                    past.update(x for x in order if hit(x,b))
                    if rank(past | {b}) == rank(past):
                        out.add(b)
                    past.add(b)
            return out
        for B,pairs in [(rows,base),(C,after),(other,target)]:
            assert rejected(B) == neighbours(pairs)
            totals['copy scans'] += 1
        assert len(selected) <= len(neighbours(target)) + len(C-other)
        cover = neighbours(base)
        for s,miss in cases:
            slack = len(cover-s) + miss - len(selected)
            assert slack >= 0
            totals['Hall tests'] += 1
            totals['tight with misses'] += bool(miss and not slack)


if __name__ == '__main__':
    rng = Random(1105)
    totals = Counter()
    for i in range(2000):
        n = 8 if i%2 else rng.randrange(4,12)
        cols = [rng.randrange(1 << (n//2)) for _ in range(n)]
        @lru_cache(None)
        def rank(s):
            return vamos(s) if i%2 else len(greedy(cols,(),s))
        test(lambda s:rank(frozenset(s)),rng.sample(range(n),n),rng,totals)
    print(totals)
