"""Exhaustive geometry and rounding checks for notes/ideals/RUN_PRICES.md."""
from collections import Counter, defaultdict
from itertools import permutations


def check(f, priority, runs, capacity, mode):
    tokens = Counter(range(f))
    cells = defaultdict(list)
    for j, (l, r) in enumerate(runs):
        tokens.update((l, r))
        d = 1 << ((r-l+1).bit_length()-1)
        a = l//d*d
        cells[d, a].append(j)
        assert l <= a+d-1 <= r
    nodes = {}

    def visit(lo, hi):
        if lo >= hi:
            return 0
        i = min(range(lo, hi), key=priority.__getitem__)
        left = visit(lo, i)
        right = visit(i+1, hi)
        mass = tokens[i]+left+right
        h = mass.bit_length()
        small = min(left, right) <= capacity*h**3
        if mode == 'cells':
            small = False
        elif mode == 'mixed':
            small = left == 0 or right == 0
        nodes[i] = (lo, hi, left, right, h, small)
        return mass

    assert visit(0, f) == f+2*len(runs)
    owner = [min(range(l, r+1), key=priority.__getitem__) for l, r in runs]
    layouts = defaultdict(dict)
    for tag, js in [(None, range(len(runs))), *cells.items()]:
        for side in (0, 1):
            for pos, j in enumerate(sorted(js, key=lambda j: runs[j][side])):
                layouts[j][tag, side] = pos//capacity

    used = set()
    spans = defaultdict(dict)
    for j, (l, r) in enumerate(runs):
        i = owner[j]
        lo, hi, left, right, h, small = nodes[i]
        assert lo <= l <= i <= r < hi
        assert len(layouts[j]) == 4
        if small:
            tag = None
            side = int(left > right)
        else:
            d = 1 << ((r-l+1).bit_length()-1)
            a = l//d*d
            tag = d, a
            assert a <= i < a+3*d and d.bit_length() <= h
            side = int(i >= a+d-1)
            x = runs[j][side]
            low, high = spans[tag, side].get(i, (x, x))
            spans[tag, side][i] = min(x, low), max(x, high)
        used.add((i, tag, side, layouts[j][tag, side]))
    for regions in spans.values():
        intervals = sorted(regions.values())
        assert all(x[1] < y[0] for x, y in zip(intervals, intervals[1:]))
    budget = 2*len(runs)
    for i, (_, _, left, right, h, small) in nodes.items():
        budget += (2*capacity+tokens[i]+min(left, right) if small
                   else 6*capacity*h)
    assert len(used)*capacity <= budget


if __name__ == '__main__':
    cases = 0
    for f in range(1, 8):
        runs = [(l, r) for l in range(f) for r in range(l, f)]
        for priority in permutations(range(f)):
            for capacity, mode in [(2, 'actual'), (3, 'mixed'), (4, 'cells')]:
                check(f, priority, runs, capacity, mode)
                cases += 1
    print(f'{cases} interval layout checks passed')
