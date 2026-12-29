"""Finite checks of the retry algorithm on partial true-grid proposals.

The order array stands in for the comparisons and the local median
primitive. This checks the search, rank branching and credit invariant.
"""
from bisect import bisect_left, bisect_right
from collections import Counter
from itertools import permutations
from random import Random


def check(rank, b, menu, stats):
    n = len(rank)
    valid = [all(y < 0 or y == r//b for r, y in zip(rank, row)) for row in menu]
    # Units of 2^(-8n) times the initial weight of one record.
    pop = {(i, ()): 1 << (8*n) for i in range(len(menu))}
    credit = 8*n + (len(menu)-1).bit_length()
    pivots, gaps, todo = [], [[]], list(range(n))
    attempts, failed = 0, [0]*len(menu)
    while todo and attempts < 3*(n+credit):
        pending = []
        for x in todo:
            attempts += 1
            total = sum(pop.values())
            # The actual algorithm learns only the outcome of the slot test.
            actual = bisect_left([rank[y] for y in pivots], rank[x])
            votes = Counter()
            choices = {}
            for key, weight in pop.items():
                i, ps = key
                q = menu[i][x]
                if q < 0:
                    continue
                lo = bisect_left(ps, q*b)
                hi = bisect_left(ps, (q+1)*b)
                assert hi-lo <= 1
                choices[key] = range(lo, hi+1)
                for j in choices[key]:
                    votes[j] += weight
            hit = False
            for _ in range(2):
                if not votes:
                    break
                left = sum(votes.values())
                for j in sorted(votes):
                    left -= 2*votes[j]
                    if left <= 0:
                        break
                if j == actual:
                    hit = True
                    break
                votes = Counter({k:w for k,w in votes.items()
                                 if k < j and actual < j or k > j and actual > j})
            if not hit:
                pending.append(x)
                for i, row in enumerate(menu):
                    failed[i] += int(row[x] >= 0)
                # Only keep nonblank records voting on the remaining side.
                pop = {key:w if key not in choices else 2*w
                       for key,w in pop.items()
                       if key not in choices or any(j in votes for j in choices[key])}
            else:
                gaps[actual].append(x)
                if len(gaps[actual]) > 2*b:
                    g = sorted(gaps[actual], key=rank.__getitem__)
                    pivots.insert(actual, g[b])
                    gaps[actual:actual+1] = [g[:b], g[b+1:]]
                    nxt = {}
                    for (i, ps), w in pop.items():
                        lo = ps[actual-1]+1 if actual else 0
                        hi = ps[actual] if actual < len(ps) else n
                        for p in range(lo+b, hi-b):
                            new = ps[:actual]+(p,)+ps[actual:]
                            if menu[i][g[b]] not in (-1, p//b):
                                continue
                            bits = 2+2*max(1, min(p-lo, hi-p-1).bit_length())
                            if w >> bits:
                                nxt[i,new] = w >> bits
                    pop = nxt
            assert sum(pop.values()) <= total
            truth = tuple(rank[y] for y in pivots)
            for i, ok in enumerate(valid):
                if ok:
                    assert pop[i,truth] >= 1 << failed[i]
        todo = pending
        stats['passes'] += 1
        stats['retries'] += len(todo)
    for i, ok in enumerate(valid):
        if ok:
            missed = sum(menu[i][x] >= 0 for x in todo)
            stats['good misses'] += failed[i]
            assert failed[i] <= credit
            assert 2*missed <= menu[i].count(-1) and 3*missed <= n
    assert all(len(g) <= 2*b for g in gaps)
    assert all((j == 0 or rank[pivots[j-1]] < rank[x]) and
               (j == len(pivots) or rank[x] < rank[pivots[j]])
               for j,g in enumerate(gaps) for x in g)
    stats['instances'] += 1


if __name__ == '__main__':
    rng = Random(51)
    stats = Counter()
    for perm in permutations(range(6)):
        for b in (1, 2):
            menu = [tuple(-1 if mask >> x & 1 else perm[x]//b for x in range(6))
                    for mask in range(64)]
            check(perm, b, menu + [tuple(x//b for x in range(6))], stats)
    for _ in range(240):
        n, b = 12, rng.randrange(1, 4)
        rank = rng.sample(range(n), n)
        menu = [tuple(y//b if rng.randrange(4) else -1 for y in rank)]
        for _ in range(8):
            menu.append(tuple(y//b if rng.randrange(3) else -1
                              for y in rng.sample(range(n), n)))
        check(rank, b, menu, stats)
    print(stats)
