"""Check lifted pairs independently by enumerating feasible swaps."""
from itertools import combinations, permutations, product


def check(k):
    m = 4*k
    ground = frozenset(range(2*m))

    def doubles(s):
        return len(s) - len({i//2 for i in s})

    bases = {frozenset(s) for s in combinations(ground, m) if doubles(s) <= k}
    tests = set()
    for b in bases:
        assert ground-b in bases
        rows = [{x} | {y for y in ground-b if (b-{x}) | {y} in bases} for x in b]
        common = set.intersection(*rows)
        assert len({i//2 for i in common}) >= k
        tests.update(frozenset(r) for r in rows)
    for pairs in combinations(range(m), k+1):
        assert frozenset(x for x in ground if x//2 in pairs) in tests
    print(k, len(bases), 'bases,', len(tests), 'distinct rows')
    if k > 1:
        return

    def closure(s):
        possible = [a for a in bases if s <= a]
        assert possible
        return ground - (frozenset.union(*possible)-s)

    count = 0
    for perm in permutations(range(m)):
        for bits in product(range(2), repeat=m):
            order = [2*i+(j ^ bits[i]) for i in perm for j in (0, 1)]
            g = frozenset()
            for i, x in enumerate(order):
                if x not in closure(g):
                    assert closure(g) == frozenset(order[:i])
                    g |= {x}
            assert g == frozenset(order[:2*k] + order[2*k:-2*k:2])
            count += 1
    print(count, 'tight orders')


if __name__ == '__main__':
    check(1)
    check(2)
