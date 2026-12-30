"""Compare simultaneous flag scans with the true quotient rank table."""
from itertools import permutations, product
from random import Random
from check_gap_replay import span


def check(cols, r, order, flag_order, scan, h):
    rows = set(range(r))
    before = {x: set(order[:order.index(x)]) for x in order}
    wins = {x for x in order if cols[x] not in span(cols, before[x])}
    w = rows & wins
    d = r - len(w)
    flag = [w.copy()]
    for x in flag_order:
        if cols[x] not in span(cols, flag[-1]):
            flag.append(flag[-1] | {x})
    assert len(flag) == d + 1
    dates = [x for x in order if x in w] + [None]
    y = [set()] + [before[x] - rows if x is not None else set(scan) for x in dates]
    def rank(a):
        return len(span(cols, a)).bit_length() - 1
    dots, depth, plan = {}, {}, {}
    for i in range(1, len(y)):
        counts = [rank(f | y[i]) - rank(f | y[i-1]) for f in flag]
        for b in range(1, d + 1):
            if counts[b-1] > counts[b]:
                assert b not in dots
                depth[b] = 1 + max((depth[t] for t in dots if dots[t] < i and t > b),
                                   default=0)
                dots[b] = i
                plan.setdefault((min(h, depth[b]), i), []).append(b)
    assert len(dots) == d
    known = [set() for _ in y]
    cost = 0
    for k in range(1, h+1):
        tasks = {}
        for (level, i), block in plan.items():
            if level != k:
                continue
            c = min(block) - 1
            floor = flag[c].union(*known[:i+1])
            bill = len(block) + sum(j < i and b > c and min(h, depth[b]) >= k
                                    for b, j in dots.items())
            tasks[i] = floor, bill, set()
        for a in scan:
            for i in sorted(tasks, reverse=True):
                floor, _, hits = tasks[i]
                if cols[a] in span(cols, floor | hits):
                    continue
                if a not in y[i]:
                    break
                hits.add(a)
        for i, (floor, bill, hits) in tasks.items():
            assert len(hits) <= bill
            known[i].update(hits)
            cost += len(hits)
    if max(depth.values(), default=0) <= h:
        assert cost == d
    reps = set()
    for i, x in enumerate(dates, 1):
        for a in known[i]:
            if cols[a] not in span(cols, w | reps):
                reps.add(a)
        cheap = before[x] & w if x is not None else w
        assert span(cols, cheap | reps) == span(cols, cheap | y[i])
    assert len(reps) == d and reps.isdisjoint(rows)
    assert all(cols[a] in span(cols, reps | (before[a] & w)) for a in scan)


if __name__ == '__main__':
    count = 0
    for extra in product(range(4), repeat=3):
        for order in permutations(range(5)):
            for h in [1, 2]:
                check([1, 2, *extra], 2, order, order[::-1], [4, 2, 3], h)
                count += 1
    rng = Random(471)
    for _ in range(1500):
        cols = [1 << i for i in range(6)] + [rng.randrange(64) for i in range(9)]
        check(cols, 6, rng.sample(range(15), 15), rng.sample(range(15), 15),
              rng.sample(range(6, 15), 9), rng.randint(1, 4))
        count += 1
    print(count, 'flag schedules passed')
