"""Exhaustive checks of sparse witnesses and the two-row sorting example."""
from itertools import combinations, permutations, product
from check_boundary import greedy
from check_pair_envelope import blocks


def projected(cols, t, order):
    rows = range(3)
    out = set()
    for j in combinations(rows, t):
        mask = sum(1 << i for i in j)
        out.update(greedy([x & mask for x in cols], (), order))
    return out


def firsts(cols, t, order):
    out = set()
    for v in range(1, 8):
        if v.bit_count() <= t:
            for i in order:
                if (v & cols[i]).bit_count() % 2:
                    out.add(i)
                    break
    return out


def sorting(r):
    cols = [1 << i for i in range(r-1)] + [(1 << r)-1]
    pairs = list(combinations(range(r-1), 2))
    tables = set()
    for order in permutations(range(r-1)):
        table = []
        for i, j in pairs:
            mask = cols[i] | cols[j]
            ans = set(greedy([x & mask for x in cols], (), (r-1,) + order))
            assert ans == {r-1, min((i, j), key=order.index)}
            table.append(next(iter(ans - {r-1})))
        assert set(table) == set(order[:-1])
        assert tuple(table) not in tables
        tables.add(tuple(table))
    return len(tables)


if __name__ == '__main__':
    count = 0
    for cols in product(range(8), repeat=3):
        pairs, _ = blocks((1, 2, 4) + cols)
        for t in range(1, 4):
            for size in range(4):
                for order in permutations(range(3), size):
                    winners = projected(cols, t, order)
                    assert winners == firsts(cols, t, order)
                    assert len(winners) <= t * pairs
                    count += 1
    print(count, 'ordered restrictions passed')
    print(sorting(8), 'distinct projection tables')
