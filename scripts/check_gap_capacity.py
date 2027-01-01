"""Exhaustive checks of simultaneous gap charges on small binary matroids."""
from itertools import combinations, permutations
from random import Random


def subsets(s):
    for size in range(len(s) + 1):
        for subset in combinations(s, size):
            yield frozenset(subset)


def check(rng):
    bags = []
    cols = []
    for _ in range(rng.randint(3, 5)):
        start = len(cols)
        cols.extend(rng.randrange(32) for _ in range(rng.randint(1, 3)))
        bags.append(tuple(range(start, len(cols))))
    keys = range(len(bags))
    labels = range(len(cols))
    owner = [i for i in keys for _ in bags[i]]

    def solve(seq):
        span = {0}
        ans = set()
        for x in seq:
            if cols[x] not in span:
                ans.add(x)
                span |= {v ^ cols[x] for v in span}
        return ans

    W = solve(labels)
    cases = tests = saved = 0
    for order in permutations(keys):
        G = solve(x for i in order for x in bags[i])
        if W == G:
            continue
        incoming = G - W
        Y = {min(y for y in incoming if owner[y] == i) for i in {owner[x] for x in incoming}}
        C = W & G
        B = W - G
        X = W - solve([*C, *Y, *sorted(B)])
        assert X <= B and len(X) == len(Y)
        cases += 1
        for D in subsets(B):
            outside = W - D
            gain = len(solve([*outside, *Y])) - len(outside)
            assert len(X & D) <= gain <= len(D)
            tests += 1
            saved += gain < len(D)
    return cases, tests, saved


if __name__ == "__main__":
    rng = Random(88434)
    rows = [check(rng) for _ in range(140)]
    print("distinct-answer cases, subset checks, strict savings:", *map(sum, zip(*rows)))
