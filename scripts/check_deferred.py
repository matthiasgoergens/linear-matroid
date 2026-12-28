"""Deferred greedy on GF(2) column matroids. Run python3 scripts/check_deferred.py.

Orders run from most to least preferred. A is the deferred side and B is
its complement. Labels distinguish all occurrences, including parallel ones.
"""
from itertools import combinations, permutations, product
from random import Random


def greedy(columns, order):
    """Reference full greedy, inserting columns by their highest pivot."""
    basis = {}
    chosen = set()
    for x in order:
        v = columns[x]
        while v:
            pivot = v.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = v
                chosen.add(x)
                break
            v ^= basis[pivot]
    return chosen


def rank(columns, xs):
    """Independent rank implementation by row operations on bit vectors."""
    rows = [columns[x] for x in xs if columns[x]]
    result = 0
    while rows:
        v = rows.pop()
        pivot = v & -v
        rows = [w ^ v if w & pivot else w for w in rows if w != v]
        result += 1
    return result


def contracted_greedy(r, contract, side_order):
    prior = contract
    answer = set()
    for x in side_order:
        after = prior | {x}
        if r(after) > r(prior):
            answer.add(x)
        prior = after
    return answer


def outside(r, a, b, before):
    """Use only comparisons having at least one endpoint in B."""
    above = {y: set() for y in b}
    for y in b:
        for x in a:
            if before(x, y):
                above[y].add(x)
    for x, y in combinations(b, 2):
        if before(x, y):
            above[y].add(x)
        else:
            above[x].add(y)
    return {y for y, h in above.items() if r(h | {y}) > r(h)}


def check(columns, order, a, contracts):
    a_order = [x for x in order if x in a]
    b = set(order) - a
    pos = {x: i for i, x in enumerate(order)}
    queries = set()

    def before(x, y):
        assert x in b or y in b
        pair = frozenset((x, y))
        assert len(pair) == 2 and pair not in queries
        queries.add(pair)
        return pos[x] < pos[y]

    def r(xs):
        return rank(columns, xs)

    selected = outside(r, a, b, before)
    assert len(queries) == len(a) * len(b) + len(b) * (len(b) - 1) // 2
    full = greedy(columns, order)
    assert selected == full & b
    assert contracted_greedy(r, selected, a_order) == full & a

    count = 0
    for x in contracts:
        assert x <= b
        # Even dependent X are valid contractions. The full greedy order
        # need only choose a basis of X before reaching the first A label.
        first = [y for y in order if y in x]
        last = [y for y in order if y in b - x]
        realised = greedy(columns, first + a_order + last)
        assert realised & a == contracted_greedy(r, x, a_order)
        count += 1
    return count


def subsets(xs):
    for k in range(len(xs) + 1):
        yield from map(set, combinations(xs, k))


def exhaustive():
    cases = contracts = 0
    for n in range(1, 5):
        ground = set(range(n))
        for columns in product(range(4), repeat=n):
            for order in permutations(range(n)):
                for a in subsets(ground):
                    contracts += check(columns, order, a, subsets(ground - a))
                    cases += 1
    return cases, contracts


def random_cases(trials):
    rng = Random(7748)
    contracts = 0
    for trial in range(trials):
        n = rng.randint(5, 32)
        rows = rng.randint(1, n + 1)
        columns = []
        for i in range(n):
            v = rng.getrandbits(rows)
            if trial % 2 and rng.random() < 0.6:
                v = rng.choice(columns + [0])
            columns.append(v)
        order = rng.sample(range(n), n)
        a = set(rng.sample(range(n), rng.randint(0, n)))
        b = set(order) - a
        x = {y for y in b if rng.getrandbits(1)}
        contracts += check(columns, order, a, (set(), b, x))
    return trials, contracts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print("Exhaustive (interleavings, contractions):", exhaustive())
    print("Random (interleavings, contractions):", random_cases(2000))
