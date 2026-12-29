"""Check the slot iteration for all update choices, then every completion."""
from collections import Counter
from itertools import combinations, product
from random import Random

from check_batch_repair import vamos
from check_fractional_probes import check
from check_boundary import greedy


def check_tables(m, low, high, stats, d=3):
    # Labels are X first, then ordered anchors Y. Public tie order on X.
    scenarios = {}
    for s in product(range(m+1), repeat=d):
        before = 0
        winners, losers = set(), set()
        for t in range(m+1):
            for x in range(d):
                if s[x] != t:
                    continue
                after = before | (1 << x)
                if low[after] > low[before]:
                    winners.add(x)
                if high[after] == high[before]:
                    losers.add(x)
                before = after
            if t < m:
                before |= 1 << (d+t)
        assert len(winners) + len(losers) >= m
        scenarios[s] = winners, losers

    def lift(u):
        w, _ = scenarios[u]
        return tuple(i + (x in w) for x, i in enumerate(u))

    # Reach every state obtained by incrementing any one eligible coordinate.
    todo = [(0,)*d]
    reached = set(todo)
    terminal = []
    while todo:
        u = todo.pop()
        w, _ = scenarios[u]
        v = lift(u)
        _, h = scenarios[v]
        assert h <= w
        for x in w - h:
            z = tuple(i + (x == y) for y, i in enumerate(u))
            assert all(a <= b for a, b in zip(v, lift(z)))
            if z not in reached:
                reached.add(z)
                todo.append(z)
            stats['updates'] += 1
        if w == h:
            terminal.append(u)
            assert 2*len(w) >= m
            for s, (a, b) in scenarios.items():
                cheap = sum(s[x] < v[x] for x in w)
                assert cheap <= len(a) and len(w)-cheap <= len(b)
            stats['terminal states'] += 1
            stats['probe checks'] += len(scenarios)
            stats[m, len(w)] += 1
    # Compare the simultaneous iteration with all single-coordinate schedules.
    u = (0,)*d
    for _ in range(m*d+1):
        v = lift(u)
        h = scenarios[v][1]
        z = tuple(i - (x in h) for x, i in enumerate(v))
        if z == u:
            break
        assert all(a <= b for a, b in zip(u, z))
        u = z
    else:
        raise AssertionError('iteration exceeded its budget')
    assert terminal == [u]
    assert all(all(a <= b for a, b in zip(u, terminal[0])) for u in reached)
    # Check even the fixed points unreachable by increasing from zero.
    for z, (w, _) in scenarios.items():
        if scenarios[lift(z)][1] == w:
            assert len(w) == len(scenarios[u][0])
            assert all(a <= b for a, b in zip(u, z))
            stats['fixed points'] += 1
    stats['tables'] += 1
    stats['states'] += len(reached)
    stats['scenarios'] += len(scenarios)


def larger(test=check_tables):
    stats = Counter()
    seen = set()

    def add(rank, a, x):
        d = len(a)
        for m in range(1, d+1):
            for y in combinations(a, m):
                z = set(a) - set(y)
                labels = x + y
                subsets = [set()]
                for label in labels:
                    subsets += [s | {label} for s in subsets]
                low = tuple(rank(s | z) - len(z) for s in subsets)
                high = tuple(rank(s) for s in subsets)
                if (low, high) not in seen:
                    seen.add((low, high))
                    test(m, low, high, stats, d)

    for a in combinations(range(8), 4):
        x = tuple(i for i in range(8) if i not in a)
        if vamos(a) == vamos(x) == 4:
            add(vamos, a, x)
    print('Vámos', stats)
    stats.clear()
    seen.clear()
    rng = Random(517)
    for d in (4, 5):
        for _ in range(8):
            a, x = tuple(range(d)), tuple(range(d, 2*d))
            while True:
                cols = [1 << i for i in a] + [rng.randrange(1, 1 << d) for _ in x]
                if len(greedy(cols, (), x)) == d:
                    break
            add(lambda s: len(greedy(cols, (), s)), a, x)
    print('Larger binary', stats)


if __name__ == '__main__':
    check(check_tables)
    larger()
