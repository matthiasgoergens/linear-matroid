"""Check threshold insertion for sorted set maxima. Labels are true ranks."""
from itertools import combinations, permutations
from random import Random


def gap(records, start, smaller):
    """Search from the known lower bound, doubling then bisecting."""
    lo = start
    step = 1
    while start + step <= len(records) and smaller(records[start + step - 1]):
        lo = start + step
        step *= 2
    hi = min(len(records), start + step - 1)
    while lo < hi:
        mid = (lo + hi) // 2
        if smaller(records[mid]):
            lo = mid + 1
        else:
            hi = mid
    return lo


def insert(sets, owners, records, x, less):
    """Update one owner per set and the ordered distinct nonempty owners."""
    idx = {y: i for i, y in enumerate(records)}
    idx[None] = -1
    incident = [j for j, a in enumerate(sets) if x in a]
    if not incident:
        return None
    first = min(idx[owners[j]] for j in incident)
    if first >= 0 and not less(records[first], x):
        return None
    start = first + 1
    pos = gap(records, start, lambda y: less(y, x))
    for j in incident:
        if idx[owners[j]] < pos:
            owners[j] = x
    records.insert(pos, x)
    used = set(owners)
    records[:] = [y for y in records if y in used]
    return pos - start


def distance(sets, seen, x):
    """Audit the shortest interval through x hitting all incident sets off x."""
    order = sorted(seen)
    i = order.index(x)
    others = [a.intersection(seen) - {x} for a in sets if x in a]
    if any(not a for a in others):
        return len(order)
    # For each left boundary take the first feasible right boundary.
    best = len(order)
    right = i
    pos = {y: j for j, y in enumerate(order)}
    for lo in range(i + 1):
        for a in others:
            if a.isdisjoint(order[lo:right+1]):
                end = min((pos[y] for y in a if pos[y] > right), default=len(order))
                if end == len(order):
                    return best
                right = end
        best = min(best, right - lo + 1)
    return best


def check(sets, arrivals):
    records, owners, seen = [], [None] * len(sets), set()
    comparisons = 0

    def less(y, x):
        nonlocal comparisons
        comparisons += 1
        return y < x

    for x in arrivals:
        prev, before = records.copy(), comparisons
        jump = insert(sets, owners, records, x, less)
        seen.add(x)
        expected = [max(a.intersection(seen), default=None) for a in sets]
        assert expected == owners
        assert records == sorted(set(expected) - {None})
        if jump is None:
            assert x not in records and comparisons - before <= 1
            continue
        threshold = min(max(a.intersection(seen) - {x}, default=-1)
                        for a in sets if x in a)
        assert jump == sum(threshold < y < x for y in prev)
        assert jump < distance(sets, seen, x)
        assert comparisons - before <= 2 + 2 * jump.bit_length()
    return comparisons


def families(n, rng):
    ground = set(range(n))
    perm = rng.sample(range(n), n)
    yield []  # isolated labels
    yield [set(), ground, ground]  # empty sets and repeated sets
    yield [{x} for x in perm]  # independent private witnesses
    yield [set(perm[:j]) for j in range(1, n+1)]  # nested
    yield [ground - {x} for x in perm]
    yield [set(perm[:j]) - {perm[i]} for j in range(1, n+1)
           for i in range(max(0, j-3), j)]
    for p in (.08, .3, .7, .96):
        yield [{x for x in ground if rng.random() < p} for _ in range(2*n)]


if __name__ == '__main__':
    # Arbitrary true orders are equivalent by renaming the labels.
    n = 4
    subsets = [set(c) for i in range(1, n+1) for c in combinations(range(n), i)]
    count = 0
    for k in range(len(subsets) + 1):
        for family in combinations(subsets, k):
            for arrival in permutations(range(n)):
                check(family, arrival)
                count += 1
    print(count, 'family and arrival pairs on four labels')
    rng = Random(60813)
    trials = 0
    for n in (8, 16, 32, 64):
        for _ in range(5):
            for family in families(n, rng):
                for order in (range(n), reversed(range(n)), rng.sample(range(n), n)):
                    check(family, order)
                    trials += 1
    print(trials, 'structured and random cases through 64 labels')
