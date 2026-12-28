"""Exact scans stand in for the repeated-key and repair solvers."""
from functools import lru_cache
from itertools import combinations
from random import Random

from check_batch_repair import scan
from check_boundary import greedy
from table_route import projected_batch


def trial(q, rng):
    basis = frozenset(range(q))
    columns = [1 << i for i in range(q)]
    columns.extend(rng.randrange(1 << q) for _ in range(q))
    labels = frozenset(range(2*q))
    order = rng.sample(list(labels), len(labels))

    @lru_cache(None)
    def rank(s):
        return len(greedy(columns, (), s))

    @lru_cache(None)
    def free(t):
        return frozenset(scan(rank, basis-t, order))

    def pool(t, k):
        return frozenset().union(*(free(t | set(j)) for j in
                                  combinations(basis-t, min(k, len(basis-t)))))

    def least(batch):
        return [min(s, key=order.index) for s in batch]

    def greatest(batch):
        return [max(s, key=order.index) for s in batch]

    certified = frozenset()
    for k in (0, 2, 4):
        # Small parameters exercise collisions, empty colours and overlap.
        m = 5
        pilot = frozenset(x for x in basis if rng.randrange(m) == 0)
        colour = [rng.randrange(m) for _ in basis]
        tests = [pilot | {i for i in basis if colour[i] in c}
                 for c in combinations(range(m), k)]
        jobs = []
        for t in tests:
            exact = free(t)
            forecast = scan(rank, basis-t, [x for x in order if x in certified])
            assert len(exact ^ forecast) <= 2*len(exact-certified)

            def minor(s, frozen=exact):
                return rank(s | frozen) - len(frozen)

            jobs.append((minor, basis-t, labels-exact))
        reports = projected_batch(jobs, least, greatest, rng)
        for t, report in zip(tests, reports, strict=True):
            assert report | free(t) == pool(t, 2)
        certified = certified.union(*reports, *(free(t) for t in tests))
        assert pool(pilot, k+2) <= certified <= free(basis)


if __name__ == '__main__':
    rng = Random(1548)
    for _ in range(150):
        trial(rng.randrange(4, 9), rng)
    print('150 three-level binary trials passed')
