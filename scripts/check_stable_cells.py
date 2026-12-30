"""Check the cell decomposition on every binary [I | A] of size 3 x 6."""
from itertools import combinations


def greedy(columns, order):
    pivots = {}
    winners = set()
    for e in order:
        v = columns[e]
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
            winners.add(e)
    return frozenset(winners)


def subsets(xs):
    for k in range(len(xs)+1):
        yield from map(frozenset, combinations(xs, k))


def check(r):
    rows = tuple(range(r))
    outsiders = tuple(range(r, 2*r))
    b, x = frozenset(rows), frozenset(outsiders)
    shuffles = []
    for slots in combinations(range(2*r), r):
        left, right = iter(rows), iter(outsiders)
        shuffles.append(tuple(next(left if i in slots else right) for i in range(2*r)))
    total = 0
    for matrix in range(1 << (r*r)):
        cols = [1 << i for i in rows] + [(matrix >> (r*i)) % (1 << r) for i in rows]

        def stable(order):
            batches = set()
            for a in subsets(rows):
                start = tuple(b-a)
                c = greedy(cols, start + order) & x
                chosen = greedy(cols, [i for i in order if i in b | c])
                if b-chosen == a:
                    batches.add(a | c)
            return batches

        proposed = stable(outsiders + rows) - {frozenset()}
        truth = [(o, greedy(cols, o), stable(o)) for o in shuffles]
        for family in subsets(proposed):
            groups = {}
            for e in x | b:
                profile = frozenset(s for s in family if e in s)
                groups.setdefault(profile, set()).add(e)
            minors = []
            for profile, cell in groups.items():
                prior = set().union(*(family-profile)) - cell
                if profile:
                    prior.intersection_update(*profile)
                forced = (prior & x) | (b - prior - cell)
                minors.append((cell, tuple(forced)))
            for order, answer, legal in truth:
                got = set()
                passed = set()
                for cell, forced in minors:
                    local = greedy(cols, forced + tuple(i for i in order if i in cell)) & cell
                    got.update(local)
                    if local == x & cell:
                        passed.update(cell)
                assert got == answer
                assert family & legal == {s for s in family if s <= passed}
                total += 1
    print(f'rank {r}, {total} family/shuffle checks')


if __name__ == '__main__':
    check(3)
