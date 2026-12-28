"""Test gate and tail claims, using direct extrema in place of batched queries.

Labels and block IDs are distinct concepts. Tail blocks can overlap, even
when their IDs occur in disjoint failure lists. Integer prices encode a
fixed strict order and the represented matroids are over the binary field.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random


def greedy(columns, order, allowed):
    pivots = {}
    basis = set()
    for x in order:
        if x not in allowed:
            continue
        v = columns[x]
        while v:
            i = v.bit_length() - 1
            if i not in pivots:
                pivots[i] = v
                basis.add(x)
                break
            v ^= pivots[i]
    return basis


def scan(x, claims, price, gate_min, tail_min, t, stats):
    failures = []
    for _ in range(t):
        if not claims:
            return 'exhausted', failures
        gate, ids = max(claims, key=lambda row: gate_min[row[0]])
        if gate_min[gate] <= price[x]:
            return 'gate failed', failures
        bad = frozenset(i for i in ids if tail_min[i] <= price[x])
        if not bad:
            return 'certified', failures
        assert all(bad.isdisjoint(prev) for prev in failures)
        failures.append(bad)
        stats['failed both tails'] += len(bad) == 2
        claims = [(g, s) for g, s in claims if bad.isdisjoint(s)]
    return 'predicted', failures


def trial(columns, price, gates, tails, rng, stats):
    n = len(columns)
    ground = frozenset(range(n))
    order = sorted(ground, key=price.__getitem__)

    @lru_cache(None)
    def rank(allowed):
        return len(greedy(columns, range(n), allowed))

    optimum = greedy(columns, order, ground)
    gate_min = [min((price[i] for i in g), default=n) for g in gates]
    tail_min = [min(price[i] for i in b) for b in tails]
    choices = [(g, ids, block.union(*(tails[i] for i in ids)))
               for g, block in enumerate(gates)
               for size in range(3)
               for ids in combinations(range(len(tails)), size)]
    false = []
    for x in ground:
        claims = []
        satisfied = False
        earlier = frozenset(i for i in ground if price[i] < price[x])
        for g, ids, union in choices:
            if x in union:
                continue
            pool = ground - union
            if rank(pool) > rank(pool - {x}):
                claims.append((g, ids))
                satisfied |= earlier.isdisjoint(union)
        assert not satisfied or x in optimum
        stats['satisfied targets'] += satisfied
        stats['claims'] += len(claims)
        for t in (1, 2, 3):
            result, failures = scan(x, claims, price, gate_min, tail_min, t, stats)
            stats[result] += 1
            assert not satisfied or result in ('certified', 'predicted')
            if result == 'certified':
                assert satisfied and x in optimum
            if result == 'predicted' and x not in optimum:
                stats[f'false at {t}'] += 1
                assert len(failures) == t and all(failures)
                assert sum(map(len, failures)) == len(set().union(*failures))
                false.append((x, failures))
                for ids in failures:
                    deleted = set().union(*(tails[i] for i in ids))
                    assert x not in deleted
                    assert x in greedy(columns, order, ground - deleted)

    # Use the same marks for every target, including overlapping blocks.
    for _ in range(24):
        marked = {i for i in range(len(tails)) if rng.randrange(3) == 0}
        deleted = set().union(*(tails[i] for i in marked))
        new = greedy(columns, order, ground - deleted)
        assert optimum - deleted <= new
        assert len(new - optimum) <= len(optimum & deleted)
        promoted = {x for x, failures in false if x not in deleted
                    and any(ids <= marked for ids in failures)}
        assert promoted <= new - optimum
        stats['joint charges'] += len(promoted)
        stats['mark trials'] += 1
    stats['instances'] += 1


def main():
    rng = Random(92287)
    stats = Counter()
    # Binary circuit, with a different singleton cut available each round.
    trial([1, 2, 4, 8, 15], list(range(5)), [frozenset()],
          [frozenset([i]) for i in range(4)], rng, stats)
    for _ in range(600):
        n = rng.randrange(4, 12)
        dim = rng.randint(1, n)
        columns = [rng.getrandbits(dim) for _ in range(n)]
        price = rng.sample(range(n), n)

        def blocks(limit):
            return [frozenset(rng.sample(range(n), rng.randint(1, limit)))
                    for _ in range(rng.randint(1, n))]

        trial(columns, price, [frozenset()] + blocks(n), blocks(4), rng, stats)
    assert all(stats[key] for key in ('gate failed', 'exhausted', 'certified',
                                      'failed both tails', 'false at 3', 'joint charges'))
    print(dict(stats))


if __name__ == '__main__':
    main()
