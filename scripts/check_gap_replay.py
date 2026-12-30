"""Check exact gap summaries, chronological replay and merged clocks."""
from itertools import permutations, product
from random import Random
from check_release_screen import subsets


def span(cols, labels):
    v = {0}
    for x in labels:
        v |= {z ^ cols[x] for z in v}
    return v


def run(cols, rows, order, t, levels, scan):
    prev = {x: set(order[:order.index(x)]) for x in order}
    outsiders = set(scan)
    fixed = rows - t
    def rank(a):
        return len(span(cols, a)).bit_length()-1
    def wins(x):
        return cols[x] not in span(cols, fixed | prev[x])
    winners = {x for x in outsiders if wins(x)}
    dates = [x for x in order if x in levels]
    for y in winners:
        assert next(x for x in order if x in t and y in prev[x]) in levels
    local, cumulative = {}, {}
    bill = 0
    for level in sorted(set(levels.values())):
        pools = {}
        for x in dates:
            if levels[x] == level:
                parent = [a for a in dates if a in prev[x] and levels[a] < level]
                floor = fixed | (t & prev[x])
                if parent:
                    floor |= cumulative[parent[-1]]
                pools[x] = floor
                local[x] = set()
        for y in scan:
            demands = [x for x in reversed(dates) if x in pools and
                       cols[y] not in span(cols, pools[x] | local[x])]
            for x in demands:
                if y not in prev[x]:
                    break
                local[x].add(y)
        for x, base in pools.items():
            assert rank(fixed | prev[x]) == rank(base) + len(local[x])
            cumulative[x] = base | local[x]
            assert span(cols, cumulative[x]) == span(cols, fixed | prev[x])
            bill += len(local[x])
    h = set()
    for x in dates:
        floor = fixed | (t & prev[x])
        for y in local[x]:
            if cols[y] not in span(cols, floor | h):
                h.add(y)
        assert span(cols, floor | h) == span(cols, fixed | prev[x])
    assert len(h) == len(winners)
    assert all(cols[y] in span(cols, fixed | (prev[y] & t) | h) for y in scan)
    return bill, len(winners)


def test(cols, rows, order, levels, scan):
    bill, d = run(cols, rows, order, rows, levels, scan)
    for t in subsets(rows):
        new = {}
        for x in order:
            if x in levels:
                a = next((a for a in order[order.index(x):] if a in t), None)
                if a is not None:
                    new[a] = min(new.get(a, levels[x]), levels[x])
        cost, loss = run(cols, rows, order, t, new, scan)
        assert cost <= bill + d and loss <= d


if __name__ == '__main__':
    rng = Random(395)
    count = 0
    for extras in product(range(4), repeat=2):
        for order in permutations(range(4)):
            for levels in product((1, 2), repeat=2):
                test([1, 2, *extras], {0, 1}, list(order), dict(enumerate(levels)), [3, 2])
                count += 1
    for _ in range(400):
        n = 5
        cols = [1 << i for i in range(n)] + [rng.randrange(1 << n) for i in range(7)]
        order = rng.sample(range(len(cols)), len(cols))
        scan = rng.sample(range(n, len(cols)), len(cols)-n)
        rows = set(range(n))
        dates = {next(x for x in order if x in rows and order.index(x) > order.index(y))
                 for y in scan if cols[y] not in span(cols, order[:order.index(y)])}
        test(cols, rows, order, {x: rng.randrange(3) for x in dates}, scan)
        count += 1
    print(count, 'schedules and all their row contractions passed')
