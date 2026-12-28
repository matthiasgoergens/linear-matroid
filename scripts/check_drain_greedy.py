"""Exhaust all legal release-time vectors up to relabelling at n=5.
Compare the batch-only tests to enumerating compatible hard orders."""
from itertools import combinations_with_replacement, permutations
from random import Random
from check_boundary import greedy


def run(n):
    rng = Random(42)
    ids = range(n)
    orders = list(permutations(ids))
    sets = [set()] + [set(i for i in ids if mask >> i & 1)
                      for mask in range(1, 1 << n)]
    count = 0
    for times in combinations_with_replacement(range(1, n+1), n):
        if any(t > i for i,t in enumerate(times, 1)):
            continue
        R = [{x for x in ids if times[x] <= j} for j in range(n+1)]
        valid = [p for p in orders if all(times[x] <= j for j,x in enumerate(p, 1))]
        for _ in range(25):
            cols = [rng.randrange(16) for x in ids]
            answers = [greedy(cols, (), p) for p in valid]
            for x in ids:
                t = times[x]
                j = next(i for i in range(t, n+1) if len(R[i]) == i)
                def raises(A):
                    return x in greedy(cols, A, [x])
                forced = raises(R[j] - {x})
                possible = any(x not in A and raises(A) and
                               all(len(R[i] & A) >= i for i in range(1,t))
                               for A in sets)
                assert forced == all(x in a for a in answers)
                assert possible == any(x in a for a in answers)
                count += 1
    return count


if __name__ == '__main__':
    print(run(5), 'label tests passed')
