"""Independent assignment oracle for ties, repeated jobs and infeasibility."""
from itertools import combinations_with_replacement, product
from slot_sweep import cached_occupied


def check(n):
    windows = [(l, r) for l in range(n) for r in range(l+1, n+1)]
    count = 0
    for m in range(n+2):
        for jobs in combinations_with_replacement(windows, m):
            feasible = {frozenset()}
            for l, r in jobs:
                feasible = {s | {i} for s in feasible for i in range(l, r) if i not in s}
            for cost in product(range(2), repeat=n):
                count += 1
                try:
                    got = cached_occupied(cost, jobs)
                except ValueError:
                    assert not feasible
                    continue
                assert got in feasible
                assert sum(cost[i] for i in got) == min(sum(cost[i] for i in s) for s in feasible)
    return count


if __name__ == '__main__':
    print(sum(check(n) for n in range(5)), 'slot cache instances passed')
