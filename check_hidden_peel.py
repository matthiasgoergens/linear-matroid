"""Check hidden exception peeling with exact short-win sets on small binary matroids.

The simulation gives each round every passing proof. It tests the deterministic
peeling implication, not the random recovery error or comparison cost.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from random import Random

from check_gate_tail import greedy


def subsets(s, limit):
    for k in range(min(limit, len(s)) + 1):
        yield from map(frozenset, combinations(s, k))


def check(columns, edges, stats):
    n = len(columns)
    ground = frozenset(range(n))
    sets = list(subsets(ground, n))
    up = [{i} for i in range(n)]
    for i, j in edges:
        up[i].add(j)
    for i in range(n):
        for row in up:
            if i in row:
                row.update(up[i])
    orders = [o for o in permutations(range(n))
              if all(o.index(i) < o.index(j) for i, j in edges)]
    answers = {frozenset(greedy(columns, o, ground)) for o in orders}
    b = {s: max(len(s & a) for a in answers) for s in sets}

    @lru_cache(None)
    def rank(s):
        return len(greedy(columns, range(n), s))

    cuts = [ground - h for h in sets if rank(h) + 1 == rank(ground)
            and all(rank(h | {x}) > rank(h) for x in ground - h)]
    for lam in (2, 3):
        s = max(sets, key=lambda a: len(a) - lam * b[a])
        assert all(len(t-s) <= lam*b[t] for t in sets)
        for order in orders:
            optimum = greedy(columns, order, ground)
            later = {x: ground.difference(order[:i+1]) for i, x in enumerate(order)}

            @lru_cache(None)
            def outside(x, u):
                return ground.difference(up[x], *(up[z] for z in u))

            def proves(x, u):
                assert u <= later[x]
                pool = outside(x, u) & live
                return rank(pool | {x}) > rank(pool)

            for d in (1, 2):
                stats['cases'] += 1
                stats['nonempty S'] += bool(s)
                # Minimal exception set for fixed cut, target and endpoints.
                # By monotonicity it suffices to check this set. Allow even
                # dearer exceptions, counting the cheap-only case separately.
                witnesses = [(c, x, u, c & outside(x, u)) for c in cuts for x in c-s
                             for u in subsets(later[x], d) if b[c & outside(x, u)] <= 1]
                credited = {x for _, x, _, _ in witnesses}
                stats['credited losers'] += len(credited - optimum)
                stats['cheap only'] += sum(not t & later[x] for _, x, _, t in witnesses)
                stats['multiple exceptions'] += sum(len(t-s) > 1 for _, _, _, t in witnesses)
                live = ground - s
                for _ in range(lam+1):
                    wave = {y for y in live if any(proves(y, u)
                            for u in subsets(later[y], d+1+lam))}
                    assert wave <= greedy(columns, order, live)
                    assert len(wave-optimum) <= len(optimum-live) <= b[s]+len(ground-s-live)
                    for c, x, u, t in witnesses:
                        if x not in live:
                            continue
                        y = min(c & live, key=order.index)
                        proof = (u | {x} | (t & live)) - {y}
                        assert len(proof) <= d+1+lam
                        assert proves(y, proof) and y in wave
                        stats['redirected proofs'] += 1
                        stats['uses deleted endpoint'] += bool(proof - live)
                    live -= wave
                    if not credited & live:
                        break
                assert credited.isdisjoint(live)


if __name__ == '__main__':
    rng, counts = Random(8581), Counter()
    check([2, 4, 3, 5, 1], [(0, 2), (1, 3)], counts)
    check([1, 1, 1, 1, 2, 2], [], counts)
    for _ in range(45):
        n = rng.randint(4, 6)
        cols = [rng.randrange(1, 1 << (n-2)) for _ in range(n)]
        known = [(x, y) for x, y in combinations(range(n), 2) if rng.random() < .35]
        check(cols, known, counts)
    assert all(counts.values())
    print(dict(counts))
