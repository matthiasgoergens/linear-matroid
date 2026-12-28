"""Check greedy boundary propagation on binary column matroids.

Run with python3 scripts/check_boundary.py.  Only comparisons in merge count towards
the algorithm.  The independent reference sorts whole subtrees for testing.
"""
from itertools import combinations, product
from random import Random


def greedy(columns, contracted, candidates):
    """Greedy on an ordered restriction, after contracting any set."""
    basis = {}

    def add(v):
        while v:
            pivot = v.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = v
                return True
            v ^= basis[pivot]
        return False

    for x in contracted:
        add(columns[x])
    return {x for x in candidates if add(columns[x])}


def merge(left, right, priority):
    i = j = 0
    result = []
    while i < len(left) and j < len(right):
        if priority[left[i]] > priority[right[j]]:
            result.append(left[i])
            i += 1
        else:
            result.append(right[j])
            j += 1
    return result + left[i:] + right[j:], i + j


def boundary(columns, tree, priority, inspect):
    """A tree is a label or an ordered pair of disjoint subtrees."""
    ground = set(range(len(columns)))

    def visit(t):
        if isinstance(t, int):
            forced, dropped, pool, count = set(), set(), [t], 0
        else:
            f, d, l, a = visit(t[0])
            g, e, r, b = visit(t[1])
            forced, dropped = f | g, d | e
            pool, comparisons = merge(l, r, priority)
            count = a + b + comparisons
        side = forced | dropped | set(pool)
        upper = greedy(columns, forced, pool)
        lower = greedy(columns, forced | (ground - side), pool)
        assert lower <= upper
        live = [x for x in pool if x in upper and x not in lower]
        forced |= lower
        dropped |= set(pool) - upper
        inspect(side, forced, dropped, live)
        return forced, dropped, live, count

    forced, _, live, count = visit(tree)
    assert not live
    return forced, count


def check(columns, tree, priority):
    ground = set(range(len(columns)))
    order = sorted(ground, key=priority.__getitem__, reverse=True)

    # Independent elimination from the low bit, with the full sorted side.
    def reference(side, contract):
        basis = {}
        selected = set()
        for x in list(contract) + [i for i in order if i in side]:
            v = columns[x]
            while v and (v & -v) in basis:
                v ^= basis[v & -v]
            if v:
                basis[v & -v] = v
                if x in side:
                    selected.add(x)
        return selected, len(basis)

    answer, rank = reference(ground, ())
    bound = 0

    def inspect(side, forced, dropped, live):
        nonlocal bound
        other = ground - side
        upper, rank_here = reference(side, ())
        lower, _ = reference(side, other)
        _, rank_other = reference(set(), other)
        gap = rank_here + rank_other - rank
        assert lower == forced and upper == side - dropped
        assert live == [x for x in order if x in upper and x not in lower]
        assert forced <= answer and dropped.isdisjoint(answer)
        assert len(live) == gap
        if other:
            bound += gap

    result, comparisons = boundary(columns, tree, priority, inspect)
    assert result == answer and comparisons <= bound
    return comparisons, bound


def trees(xs):
    """All rooted binary partition trees up to swapping siblings."""
    if len(xs) == 1:
        yield xs[0]
        return
    for k in range(len(xs) - 1):
        for extra in combinations(xs[1:], k):
            left = (xs[0],) + extra
            right = tuple(x for x in xs if x not in left)
            for a in trees(left):
                for b in trees(right):
                    yield (a, b)


def exhaustive():
    cases = 0
    for n in range(1, 6):
        labels = tuple(range(n))
        shapes = list(trees(labels))
        # Relabelling simultaneously permutes columns and leaves. Thus fixing
        # the priority order covers all strict orders on the labelled inputs.
        for columns in product(range(4), repeat=n):
            for tree in shapes:
                check(columns, tree, labels)
                cases += 1
    return cases


def random_cases(trials):
    rng = Random(73041)
    comparisons = budget = 0
    for case in range(trials):
        n = rng.randint(1, 64)
        rows = rng.randint(1, n + 2)
        columns = []
        for i in range(n):
            v = rng.getrandbits(rows)
            if case % 2 and rng.random() < 0.6:
                v = rng.choice(columns + [0, 0])
            columns.append(v)
        labels = list(range(n))
        priority = rng.sample(labels, n)
        rng.shuffle(labels)

        def make_tree(xs):
            if len(xs) == 1:
                return xs[0]
            if case % 3 == 0:
                k = rng.choice((1, len(xs) - 1))
            elif case % 3 == 1:
                k = len(xs) // 2
            else:
                k = rng.randrange(1, len(xs))
            return make_tree(xs[:k]), make_tree(xs[k:])

        c, b = check(columns, make_tree(labels), priority)
        comparisons += c
        budget += b
    return comparisons, budget


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print("Exhaustive matrix/tree cases:", exhaustive())
    trials = 2000
    calls, budget = random_cases(trials)
    print(f"{trials} random cases: {calls} comparisons, sum of bounds {budget}")
