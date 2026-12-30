"""Exhaust binary matroids with three outsiders and two sorted anchors."""
from itertools import permutations, product
from random import Random

from check_flag_radius import dense, greedy, ranks


def schedules(n, m):
    """Return every order respecting the chain, grouped by outsider slots."""
    bits = tuple(1 << i for i in range(n + m))
    chains = {}
    for order in permutations(bits):
        anchors = tuple(x for x in order if x >= 1 << n)
        if anchors != bits[n:]:
            continue
        slots = [0] * (m + 1)
        t = 0
        for x in order:
            if x < 1 << n:
                slots[t] |= x
            else:
                t += 1
        chains.setdefault(tuple(slots), []).append(order)
    assert len(chains) == (m + 1)**n
    return chains


def check(rank, n, m, orders, intervals=None):
    masks = range(1 << n)
    full = (1 << n) - 1
    limits = intervals or [(0, m)]*n
    rows = [[s.bit_count() for s in masks]]
    for t in range(m + 1):
        prefix = ((1 << t) - 1) << n
        expired = sum(1 << i for i, (_, u) in enumerate(limits) if u < t)
        future = sum(1 << i for i, (l, _) in enumerate(limits) if l > t)
        prefix |= expired
        rows.append([rank[prefix | (s & ~future)] - rank[prefix] +
                     (s & future).bit_count() for s in masks])
    rows.append([0] * (1 << n))
    ps = [dense(row) for row in rows]
    assert ps[0] == 0 and ps[-1] == full
    assert all(p & ~q == 0 for p, q in zip(ps, ps[1:]))

    prices = []
    for t, (a, b, p, q) in enumerate(zip(rows, rows[1:], ps, ps[1:])):
        layer = q ^ p
        must = sum(1 << i for i, (_, u) in enumerate(limits) if u < t) & layer
        cant = sum(1 << i for i, (l, _) in enumerate(limits) if l >= t) & layer
        costs = {y: y.bit_count() - (a[p | y] - a[p]) + b[q] - b[p | y]
                 for y in masks if not y & ~layer and not must & ~y and not y & cant}
        prices.append((layer, costs))
    formula = sum(max(costs.values()) for _, costs in prices)

    worst = diameter = 0
    split = sum((p ^ q).bit_count() % 2 for p, q in zip(ps[1:-2], ps[2:-1]))
    if (intervals is None and 2 * rank[-1] == n + m and
            all(2 * value >= s.bit_count() for s, value in enumerate(rank))):
        assert 2 * formula == n - split
    splits = {}

    for slots, schedules_in_slots in orders.items():
        if intervals and any(s & (1 << i) and not l <= t <= u
                             for t, s in enumerate(slots) for i, (l, u) in enumerate(limits)):
            continue
        guess = sum(s & ~p for s, p in zip(slots, ps[1:-1]))
        answers = {greedy(rank, order) for order in schedules_in_slots}
        outsider_guess = guess
        for j in range(m):
            anchor = 1 << (n+j)
            before = (anchor - (1 << n)) | ps[j+1] | (outsider_guess & ps[j+2])
            if rank[before | anchor] > rank[before]:
                guess |= anchor
        local = max((guess ^ x).bit_count() for x in answers)
        splits.setdefault(outsider_guess, [0, set()])
        splits[outsider_guess][0] = max(splits[outsider_guess][0], local)
        splits[outsider_guess][1].update(answers)
        answers = {x & full for x in answers}
        assert local <= formula
        assert len({x.bit_count() for x in answers}) == 1
        worst = max(worst, max((outsider_guess ^ x).bit_count() for x in answers))
        diameter = max(diameter, max((x ^ y).bit_count() for x in answers for y in answers))
    for early, (error, possibilities) in splits.items():
        assert error == sum(costs[early & layer] for layer, costs in prices)
        radius = max((x ^ y).bit_count() for x in possibilities for y in possibilities)
        assert radius == 2 * error
    assert 2 * worst == diameter == 2 * formula, (rank, ps, worst, diameter, formula)


if __name__ == '__main__':
    n, m, k = 3, 2, 3
    orders = schedules(n, m)
    total = 0
    for columns in product(range(1 << k), repeat=n + m):
        check(ranks(columns, k), n, m, orders)
        total += 1
    print(f'{total} matrices, {total * len(orders)} slot assignments, '
          f'{total * sum(map(len, orders.values()))} orders')

    rng = Random(918)
    for n, m in [(3, 2), (4, 2), (3, 3)]:
        orders = schedules(n, m)
        for _ in range(500):
            rank = ranks([rng.randrange(16) for _ in range(n+m)], 4)
            limits = [sorted(rng.choices(range(m+1), k=2)) for _ in range(n)]
            check(rank, n, m, orders, limits)
            check(rank, n, m, orders)
    print('1500 random interval instances and their unrestricted counterparts')
