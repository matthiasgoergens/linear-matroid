"""Exhaust all samples and hidden row sets for small binary matrices."""
from itertools import product
from check_release_screen import greedy, subsets


def check(cols, r):
    ground = frozenset(range(len(cols)))
    rows = frozenset(range(r))
    sets = subsets(ground)
    parts = subsets(rows)
    sub = {u: subsets(u) for u in parts}
    rank = {s: len(greedy(cols, ground, set(), s)) for s in sets}
    releases = {}
    sharp = improved = 0
    for s in sets:
        f = {x: 2*(rank[s | (rows-x)]-len(rows-x)) for x in parts}
        q = {x: min(f[y]+len(x-y) for y in sub[x]) for x in parts}
        chosen = set()
        for i in range(r):
            prefix = frozenset(range(i))
            if q[prefix | {i}] > q[prefix]:
                chosen.add(i)
        assert len(chosen) == q[rows]
        releases[s] = chosen
        for u in parts:
            bases = [t for t in sub[u] if rank[s | t] == rank[s | u] == rank[s]+len(t)]
            d = min(len(x & y) for x in bases for y in bases)
            assert d == max(2*(rank[s | u]-rank[s | (u-t)])-len(t) for t in sub[u])
            assert len(u-chosen) <= q[rows-u]+len(u)-q[rows] <= d
            sharp += 0 < d == len(u-chosen)
            improved += d < rank[s | u]-rank[s]
    for s in sets:
        for x in ground-s:
            larger = releases[s | {x}]
            assert releases[s] <= larger and len(larger-releases[s]) <= 2
    return sharp, improved


if __name__ == '__main__':
    runs = []
    for r in (2, 3):
        for extra in product(range(2**r), repeat=3):
            runs.append(check([1 << i for i in range(r)]+list(extra), r))
    print(len(runs), 'matrices,', sum(x for x, _ in runs), 'positive tight cases,',
          sum(y for _, y in runs), 'strict savings over one basis')
