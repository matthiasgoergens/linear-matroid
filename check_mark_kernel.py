"""Test weighted representative families and simultaneous random deletion.

The code orders prices directly. It tests the combinatorial guarantees,
including conditional survival probabilities, not comparison complexity.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from random import Random

from check_gate_tail import greedy


def subsets(items, limit):
    for size in range(limit + 1):
        yield from combinations(items, size)


P = 101


@lru_cache(None)
def tensor(ids, k):
    v = (1,)
    for i in ids:
        v = tuple(a * pow(i, j, P) % P for a in v for j in range(k+1))
    return v


def reduce_group(terms, k):
    pivots, keep = {}, []
    for gate, ids in sorted(terms, key=lambda term: -term[0]):
        v = tensor(ids, k)
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                inv = pow(v[j], -1, P)
                pivots[j] = tuple(y * inv % P for y in v)
                keep.append((gate, ids))
                break
            v = tuple((y - v[j]*z) % P for y, z in zip(v, pivots[j]))
    return keep


def verify(terms, keep, k, minima, price, stats):
    r = len(terms[0][1])
    assert len(keep) <= (k+1)**r
    for forbidden in subsets(range(len(minima)), k):
        # Preserving the maximum for each forbidden set suffices for
        # every individual term that avoids the set, including gate ties.
        avoid = set(forbidden).isdisjoint
        def best(rows):
            return max((g for g, ids in rows if avoid(ids)), default=-1)
        assert best(terms) == best(keep)
        stats['avoidance tests'] += 1

    if not any(g > price and all(minima[i] > price for i in ids)
               for g, ids in terms):
        return
    stats['passing groups'] += 1
    failures = {frozenset(i for i in ids if minima[i] < price)
                for g, ids in keep if g > price}
    assert failures
    if frozenset() in failures:
        return  # survival probability one
    stats['lost passing groups'] += 1
    relevant = set().union(*failures)
    # Each independent mark has probability 1/3. Count outcomes on
    # relevant IDs with multiplicity two for every unmarked ID.
    m = len(relevant)
    misses = sum(2**(m-len(mark)) for mark in subsets(relevant, m)
                 if not any(f.issubset(mark) for f in failures))
    t = k//r + 1
    assert misses * 3**(r*t) <= (3**r - 1)**t * 3**m
    stats['nontrivial mark patterns'] += 2**m


def trial(columns, order, gates, blocks, k, rng, stats):
    assert len(blocks) <= P
    n = len(columns)
    ground = frozenset(order)
    price = {x: i for i, x in enumerate(order)}
    minima = [min(map(price.get, b)) for b in blocks]
    optimum = greedy(columns, order, ground)

    @lru_cache(None)
    def rank(s):
        return len(greedy(columns, order, s))

    rows = defaultdict(list)
    for ids in subsets(range(len(blocks)), 3):
        ids = tuple(sorted(ids, key=lambda i: -len(blocks[i])))
        cut = frozenset().union(*(blocks[i] for i in ids))
        for gate in gates:
            g = min(map(price.get, gate), default=n)
            rest = ground - cut - gate
            for x in rest:
                if rank(rest) > rank(rest - {x}):
                    rows[x].append((g, ids))
                    stats['claims'] += 1
    yes, deleted = set(), set()
    for stage in range(4):
        groups = defaultdict(list)
        for x, terms in rows.items():
            for g, ids in terms:
                if not ids:
                    if g > price[x]:
                        yes.add(x)
                else:
                    scale = len(blocks[ids[0]]).bit_length() - 1
                    groups[x, scale, len(ids)].append((g, ids))
        if not groups:
            break
        assert stage < 3
        rows = defaultdict(list)
        marked = {i for i in range(len(blocks)) if rng.randrange(3) == 0}
        deleted.update(*(blocks[i] for i in marked))
        for (x, scale, r), terms in groups.items():
            keep = reduce_group(terms, k)
            verify(terms, keep, k, minima, price[x], stats)
            stats['groups'] += 1
            stats['reduced away'] += len(terms) - len(keep)
            for g, ids in keep:
                tail = tuple(i for i in ids if i not in marked)
                if tail:
                    g = min(g, minima[tail[0]])
                rows[x].append((g, tail[1:]))
    new = greedy(columns, order, ground - deleted)
    assert yes - deleted <= new
    assert optimum - deleted <= new
    assert len(new - optimum) <= len(optimum & deleted)
    stats['false positives promoted'] += len(yes - optimum - deleted)
    stats['instances'] += 1


def main():
    rng, stats = Random(19220), Counter()
    for k in (1, 2):
        # A coloop with k+1 cheap singleton options before the only
        # dear singleton. The kernel loses the latter at a gate tie.
        n = k + 3
        trial([1 << j for j in range(n)], list(range(n)), [frozenset()],
              [frozenset([i]) for i in range(n) if i != k+1], k, rng, stats)
        for _ in range(220):
            n = rng.randint(5, 10)
            dim = rng.randint(1, n)
            columns = [rng.getrandbits(dim) for _ in range(n)]
            gates = [frozenset()] + [frozenset(rng.sample(range(n), rng.randint(1, n)))
                                     for _ in range(3)]
            blocks = [frozenset(rng.sample(range(n), rng.randint(1, 4)))
                      for _ in range(rng.randint(4, 8))]
            trial(columns, rng.sample(range(n), n), gates, blocks, k, rng, stats)
    assert stats['lost passing groups'] and stats['false positives promoted']
    print(dict(stats))


if __name__ == '__main__':
    main()
