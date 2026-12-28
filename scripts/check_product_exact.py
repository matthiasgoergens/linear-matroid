"""Finite regression checks for PRODUCT_EXACT.md, using strict integer keys."""
from itertools import permutations, product
from math import factorial


def stack(order):
    live = []
    pairs = []
    for i, x in enumerate(order):
        if live and order[live[-1]] > x:
            pairs.append((live.pop(), i))
        else:
            live.append(i)
    return live, pairs


def check_stack():
    for order in permutations(range(8)):
        live, pairs = stack(order)
        assert sorted(order[i] for i in live) == [order[i] for i in live]
        for lo, hi in pairs:
            inner = [(a, b) for a, b in pairs if lo <= a < b <= hi]
            assert len(inner)*2 == hi-lo+1
            assert all(order[a] > order[b] for a, b in inner)
    print(f'{factorial(8)} stack orders')


def check_marks():
    # Vary positions of completed anchors inside each elementary interval.
    # The mass bound uses the entire touched intervals, so no enumeration
    # of positions within an interval is necessary.
    count = 0
    d = 3
    for sizes in product(range(6), repeat=7):
        marks = {0, len(sizes)}
        heavy = set()
        running = 0
        for k, size in enumerate(sizes, 1):
            if size > d:
                heavy.add(k)
                marks.update((k-1, k, min(k+1, len(sizes))))
                running = 0
            else:
                running += size
                if running >= d:
                    marks.add(k)
                    running = 0
        cuts = sorted(marks)
        for a, b in zip(cuts, cuts[1:]):
            if b == a+1 and (a in heavy or b in heavy):
                continue
            assert not heavy.intersection(range(a, b+1))
            assert sum(sizes[max(a-1, 0):b]) <= 4*d
        count += 1
    print(f'{count} mass profiles')


def greedy(columns, keys):
    span = {0}
    winners = set()
    for i in sorted(range(len(keys)), key=keys.__getitem__):
        v = columns[i]
        if v not in span:
            span |= {x ^ v for x in span}
            winners.add(i)
    return winners


def check_brackets():
    # Points at 0, 4, 8, with three additional labels in open brackets.
    # Positions for the extra labels are distinct integers between points.
    intervals = [(0, 4), (4, 8), (0, 8)]
    count = 0
    for columns in ((1, 2, 4, 3, 5, 6), (1, 2, 3, 1, 2, 3),
                    (0, 1, 1, 2, 2, 4)):
        for brackets in product(intervals, repeat=3):
            endpoints = ((0, 0), (4, 4), (8, 8)) + brackets
            left = [(a, int(a < b), i) for i, (a, b) in enumerate(endpoints)]
            right = [(b, -int(a < b), i) for i, (a, b) in enumerate(endpoints)]
            optimistic, forced = set(), set()
            for i in range(6):
                high, low = right.copy(), left.copy()
                high[i], low[i] = left[i], right[i]
                if i in greedy(columns, high):
                    optimistic.add(i)
                if i in greedy(columns, low):
                    forced.add(i)
            charges = (optimistic - greedy(columns, right),
                       greedy(columns, left) - forced)
            assert len(optimistic - forced) == sum(map(len, charges))
            assert all(not c.intersection(range(3)) for c in charges)
            actual = []
            for pos in permutations((1, 2, 3, 5, 6, 7), 3):
                if all(a < x < b for (a, b), x in zip(brackets, pos)):
                    actual.append(greedy(columns, (0, 4, 8) + pos))
                    count += 1
            assert set.union(*actual) == optimistic
            assert set.intersection(*actual) == forced
    print(f'{count} bracket completions')


if __name__ == '__main__':
    check_stack()
    check_marks()
    check_brackets()
