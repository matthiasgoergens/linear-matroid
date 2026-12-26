"""Exhaustive assignment checks, plus larger checks against the exact sweep."""
from itertools import combinations_with_replacement, product
from random import Random
from slot_layers import schedule
import slot_cross
from slot_sweep import occupied


def check(cost, jobs, feasible=None):
    for hybrid in (True, False):
        test(schedule, cost, jobs, feasible, hybrid)
        test(slot_cross.schedule, cost, jobs, feasible, hybrid)


def test(schedule, cost, jobs, feasible, hybrid):
    try:
        a = schedule(cost, jobs, hybrid=hybrid)
    except ValueError:
        a = None
    if feasible is not None:
        if not feasible:
            assert a is None
            return
        assert a is not None and frozenset(a) in feasible
        assert sum(cost[i] for i in a) == min(sum(cost[i] for i in s) for s in feasible)
    else:
        try:
            opt = occupied(cost, jobs)
        except ValueError:
            assert a is None
            return
        assert a is not None and set(a) == opt
    assert len(set(a)) == len(jobs) == len(a)
    assert all(l <= i < r for i, (l, r) in zip(a, jobs))


if __name__ == '__main__':
    count = 0
    for n in range(5):
        windows = [(l, r) for l in range(n) for r in range(l+1, n+1)]
        for m in range(n+2):
            for jobs in combinations_with_replacement(windows, m):
                feasible = {frozenset()}
                for l, r in jobs:
                    feasible = {s | {i} for s in feasible for i in range(l, r) if i not in s}
                for cost in product(range(2), repeat=n):
                    check(cost, jobs, feasible)
                    count += 1
    rng = Random(4751)
    for _ in range(3000):
        n = rng.randint(1, 90)
        jobs = [tuple(sorted(rng.sample(range(n+1), 2))) for _ in range(rng.randrange(n+1))]
        check([rng.randrange(-9, 10) for _ in range(n)], jobs)
    print(count, 'exhaustive and 3000 random schedules passed')
