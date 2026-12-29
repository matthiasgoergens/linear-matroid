"""Exhaustive small checks for ordered greedy by first-span forecasts."""
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations


def matroids(n):
    """Enumerate labelled matroids via the basis exchange axiom."""
    for r in range(n + 1):
        candidates = [sum(1 << i for i in b) for b in combinations(range(n), r)]
        for size in range(1, len(candidates) + 1):
            for bases in combinations(candidates, size):
                if all(any((b ^ x ^ y) in bases for y in bits(c & ~b))
                       for b in bases for c in bases for x in bits(b & ~c)):
                    yield [max((s & b).bit_count() for b in bases) for s in range(1 << n)]


def bits(s):
    while s:
        yield s & -s
        s &= s - 1


@lru_cache(None)
def trees(lo, hi):
    """All BSTs on the half-open interval of positions."""
    if lo == hi:
        return (None,)
    return tuple((i, l, r) for i in range(lo, hi)
                 for l in trees(lo, i) for r in trees(i + 1, hi))


def spans(rank, winners, positions, n):
    times = [0 if rank[1 << x] == 0 else None for x in range(n)]
    basis = 0
    for y, t in zip(winners, positions):
        basis |= 1 << y
        for x in range(n):
            if times[x] is None and rank[basis | 1 << x] == rank[basis]:
                times[x] = t
    assert None not in times
    return tuple(times)


def greedy(rank, order):
    basis = 0
    for x in order:
        if rank[basis | 1 << x] > rank[basis]:
            yield x
            basis |= 1 << x


def records(n, rank):
    for basis in permutations(range(n), rank[-1]):
        if rank[sum(1 << x for x in basis)] != len(basis):
            continue
        for places in combinations(range(1, n+1), len(basis)):
            ts = spans(rank, basis, places, n)
            for tree in trees(1, n+1):
                yield ts, (), (tree,), 1


def run(order, rank, initial, stats):
    n = len(order)
    pos = {x:i+1 for i, x in enumerate(order)}
    winners = tuple(greedy(rank, order))
    true = spans(rank, winners, tuple(pos[y] for y in winners), n)
    chain = []
    lower = [None]*n
    upper = [None]*n
    pending = set(order)
    expires = set()
    pop = initial
    while pending:
        ix = {x:i+1 for i, x in enumerate(chain)}
        x = min(pending, key=lambda y: (ix.get(lower[y], 0), y))
        lo, hi = ix.get(lower[x], 0), ix.get(upper[x], len(chain)+1)
        prefix = sum(1 << y for y in chain[:lo])
        discard = rank[prefix | 1 << x] == rank[prefix]
        assert discard == (true[x] <= pos.get(lower[x], 0))
        if discard:
            pending.remove(x)
            stats['discard'] += 1
            if x in expires:
                stats['expired'] += 1
                expires.remove(x)
            continue
        assert x not in expires
        assert pos.get(lower[x], 0) < true[x] <= pos[x] < pos.get(upper[x], n+1)
        votes = Counter()
        live = []
        actual = tuple(pos[y] for y in chain)
        for rec in pop:
            times, ps, gaps, w = rec
            j = bisect_left(ps, times[x])
            if lo <= j < hi:
                votes[j] += w
                live.append((j, rec))
        assert any(t == true and ps == actual for _, (t, ps, _, _) in live)
        total = sum(votes.values())
        seen = 0
        for z in sorted(votes):
            seen += votes[z]
            if 8*seen >= 7*total:
                break
        # Read outcomes only at the two slot boundaries.
        if z and pos[x] < pos[chain[z-1]]:
            upper[x] = chain[z-1]
            pop = [rec for j, rec in live if j < z]
            assert 8*sum(rec[-1] for rec in pop) < 7*total
            stats['left'] += 1
        elif z < len(chain) and pos[x] > pos[chain[z]]:
            lower[x] = chain[z]
            pop = [(t, ps, gaps, w*(4 if j > z else 1))
                   for j, (t, ps, gaps, w) in live]
            assert 8*sum(rec[-1] for rec in pop) <= 11*total
            if bisect_left(actual, true[x]) <= z:
                expires.add(x)
            else:
                stats['boosted'] += 1
            stats['right'] += 1
        else:
            pending.remove(x)
            chain.insert(z, x)
            pop = []
            for _, (t, ps, gaps, w) in live:
                if gaps[z] is not None:
                    p, l, r = gaps[z]
                    pop.append((t, ps[:z]+(p,)+ps[z:], gaps[:z]+(l, r)+gaps[z+1:], w))
            stats['insert'] += 1
        assert any(t == true and ps == tuple(pos[y] for y in chain)
                   for t, ps, _, _ in pop)
    assert not expires
    assert tuple(greedy(rank, chain)) == winners
    stats['runs'] += 1


if __name__ == '__main__':
    stats = Counter()
    for n in range(1, 5):
        for rank in matroids(n):
            stats['matroids'] += 1
            initial = tuple(records(n, rank))
            for order in permutations(range(n)):
                run(order, rank, initial, stats)
    print(stats)
