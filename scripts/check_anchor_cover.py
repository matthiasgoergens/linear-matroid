"""Reduced cutoffs to exercise the sliding windows and promotion step."""
from collections import Counter
from itertools import combinations, permutations
from random import Random

from check_change_cover import check, evaluate


def endpoints(o, W, P):
    core = [x for x in o if x in W]
    C = set(o) - W
    l = {x: max([0]+[i for i, y in enumerate(core, 1) if (y, x) in P]) for x in C}
    r = {x: min([len(core)+1]+[i for i, y in enumerate(core, 1) if (x, y) in P]) for x in C}
    return core, C, l, r


def reach(C, P, t):
    pairs = {(x, x) for x in C}
    for _ in range(t):
        pairs = {(x, z) for x, y in pairs for z in C if (y, z) in P}
    return pairs


def promote(o, W, P, k, stats):
    core, C, l, r = endpoints(o, W, P)
    bad = {(y, x) for y, x in reach(C, P, 2*k+1) if r[y] > l[x]}
    up = {y for y in C if not W.intersection([u for u in o if (y, u) in P][:k])}
    down = {x for x in C if not W.intersection([u for u in o if (u, x) in P][-k:])}
    assert all(y in up or x in down for y, x in bad)
    # A maximal matching suffices. This check enumerates active edges.
    rows, cols = set(), set()
    for y, x in sorted(bad):
        if y not in rows and x not in cols:
            rows.add(y)
            cols.add(x)
    assert len(rows) <= len(up)+len(down)
    stats['promoted'] += len(rows | cols)
    return W | rows | cols


def solve(o, W, M, N, P, stats, k=1):
    W = promote(o, W, P, k, stats)
    core, C, l, r = endpoints(o, W, P)
    assert all(r[y] <= l[x] for y, x in reach(C, P, 2*k+1))
    prev = r
    events = Counter()
    values = Counter()
    for t in range(2*k+1):
        nxt = {x: max([l[x]]+[prev[y] for y in C if (y, x) in P]) for x in C}
        # The predecessor releases are dominated by l[x].
        def key(x):
            if x in W:
                return core.index(x)+1, 1, x
            return prev[x], 2 if prev[x] == l[x] else 0, x
        artificial = sorted(o, key=key)
        assert all(artificial.index(x) < artificial.index(y) for x, y in P)
        for sign, rank in [(1, M), (-1, N)]:
            mask = evaluate(artificial, rank)
            if t == 0:
                for x in o:
                    values[x] += sign*mask[x]
            B = frozenset(x for x in mask if mask[x])
            for x in C:
                if mask[x]:
                    price = prev[x]
                else:
                    price = max([nxt[x]]+[key(y)[0] for y in B
                                           if rank((B-{y}) | {x}) == len(B)])
                assert nxt[x] <= price <= prev[x]
                if l[x] < price < r[x]:
                    events[x, core[price-1]] += sign
        prev = nxt
        if prev == l:
            break
    assert prev == l
    tests = Counter()
    for (x, w), delta in events.items():
        if delta:
            tests[w] += 1
            assert abs(delta) == 1
            if o.index(x) < o.index(w):
                values[x] += delta
                values[w] -= delta
    assert max(tests.values(), default=0) <= 2
    stats['windows', t+1] += 1
    return dict(values)


def median(m):
    for core in permutations(range(m)):
        for i, x in enumerate(core):
            y = 2*m-1-i
            prefix = core[:i]+tuple(range(m, y))
            assert len(prefix) == m-1 and x not in prefix and y not in prefix


if __name__ == '__main__':
    stats = Counter()
    print(sum(check(seed, stats, solve) for seed in range(150)), 'binary orders')
    rng = Random(521)
    for _ in range(300):
        o = list(range(24))
        rng.shuffle(o)
        chain = iter(range(18))
        o = [next(chain) if x < 18 else x for x in o]
        P = set(combinations(range(18), 2))
        W = set(range(18, 24)) | set(rng.sample(range(18), 2))
        t = rng.randrange(1, len(o))
        ans = solve(o, W, lambda U: min(t, len(U)), lambda U: min(t-1, len(U)),
                    P, stats, rng.choice((1, 2, 3)))
        assert all(ans[x] == (i == t-1) for i, x in enumerate(o))
    median(7)
    print(stats)
