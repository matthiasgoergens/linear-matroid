"""Check every minor basis against an independent matching enumeration."""
from itertools import combinations_with_replacement
from random import Random
from interval_contract import contract


def bases(jobs):
    choices = {0}
    for left, right in jobs:
        choices = {s | (1 << x) for s in choices for x in range(left, right+1)
                   if not (s >> x & 1)}
    return choices


def check(n, jobs, full, c):
    kept, residual = contract(n, jobs, [i for i in range(n) if c >> i & 1])
    expected = {s & ~c for s in full}
    size = min(map(int.bit_count, expected))
    expected = {s for s in expected if s.bit_count() == size}
    actual = {sum(1 << x for i, x in enumerate(kept) if s >> i & 1)
              for s in bases(residual)}
    assert expected == actual, (jobs, c, residual, expected, actual)


if __name__ == '__main__':
    count = 0
    for n in range(5):
        windows = [(l, r) for l in range(n) for r in range(l, n)]
        for k in range(n+1):
            for jobs in combinations_with_replacement(windows, k):
                full = bases(jobs)
                if full:
                    for c in range(1 << n):
                        check(n, jobs, full, c)
                        count += 1
    rng = Random(2349)
    for _ in range(3000):
        n = rng.randrange(5, 12)
        jobs = [(rng.randrange(i+1), rng.randrange(i, n))
                for i in rng.sample(range(n), rng.randrange(n+1))]
        check(n, jobs, bases(jobs), rng.randrange(1 << n))
    print(count, 'exhaustive and 3000 random contractions')
