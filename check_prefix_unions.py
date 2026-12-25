"""Check hidden row unions, both searches, and the interval-job separation."""
from collections import Counter
from itertools import combinations
from random import Random

from check_tree_prices import tree

rng = Random(52867)


def rank(columns):
    pivots = {}
    for x in columns:
        while x:
            b = x.bit_length()
            if b not in pivots:
                pivots[b] = x
                break
            x ^= pivots[b]
    return len(pivots)


def check(n, d, shape):
    # Labels are positions in the true weight order.
    columns = [rng.randrange(1 << rng.randint(1, min(14, n))) for _ in range(n)]
    kids, sets, lists, rows, parent = [], [], [], [], {}

    def visit(t):
        children = [] if isinstance(t, int) else [visit(c) for c in t]
        i = len(kids)
        kids.append(children)
        sets.append(frozenset().union(*(sets[c] for c in children))
                    if children else frozenset([t]))
        chains = [[] for _ in range(d)]
        for c in children:
            parent[c] = i
            rng.choice(chains).append(c)
        lists.append(chains)
        family = set()
        if children:
            for _ in range(2*len(children)+1):
                row = frozenset().union(*(sets[c] for chain in chains
                    for c in chain[:rng.randrange(len(chain)+1)]))
                if row:
                    family.add(row)
        rows.append(family)
        return i

    root = visit(tree(n, shape))
    scale = [len(s).bit_length() for s in sets]

    def finish(s):
        reduced = {}
        t = -1
        for x in sorted(s):
            a = columns[x]
            while a:
                p = a.bit_length()
                if p not in reduced:
                    reduced[p] = a
                    t = x
                    break
                a ^= reduced[p]
        return t

    def covered(family):
        return {y for s in family for y in s if finish(s) < y}

    hidden = []
    for family in rows:
        acc = frozenset()
        unions = set()
        for k in sorted(set(map(finish, family))):
            acc = acc.union(*(s for s in family if finish(s) == k))
            assert finish(acc) <= k
            unions.add(acc)
        hidden.append(unions)
    all_rows = set().union(*hidden)
    assert all(a.isdisjoint(b) or a <= b or b <= a for a, b in combinations(all_rows, 2))
    targets = covered(all_rows)
    assert covered(set().union(*rows)) <= targets
    w = set(range(n)) - targets
    marked = {(i, s) for i, h in enumerate(hidden) for s in h
              if rank(columns[x] for x in s & w) == rank(columns[x] for x in s)}
    chosen = {y: min(((i, s) for i, s in marked if y in s), key=lambda z: (len(z[1]), z[0]))
              for y in targets}
    costs = {s: max(s & w, default=-1) for _, s in marked}
    assert all(costs[s] < y for y, (_, s) in chosen.items())
    checked = Counter()
    for v in range(root+1):
        if not kids[v] or v != root and scale[v] == scale[parent[v]]:
            continue
        path, side, spine = [], {}, {}
        u = v
        while u is not None:
            path.append(u)
            spine[u] = next((c for c in kids[u] if scale[c] == scale[u]), None)
            side[u] = [[c for c in chain if c != spine[u]] for chain in lists[u]]
            u = spine[u]
        up = [[c for i in reversed(path) for c in side[i][j]] for j in range(d)]
        sweeps = {None: up, **{i: side[i] for i in path[:-1]}}
        for key, order in sweeps.items():
            def location(i, s):
                return None if spine[i] is None or sets[spine[i]] <= s else i

            active = {(i, s) for i, s in marked if i in path and location(i, s) == key}
            home = {x: c for chain in order for c in chain for x in sets[c]}
            p = {c: min((costs[s] for _, s in active if sets[c] <= s), default=n)
                 for chain in order for c in chain}
            for chain in order:
                assert [p[c] for c in chain] == sorted(p[c] for c in chain)
            for y, z in chosen.items():
                if z not in active:
                    continue
                checked['path' if key is None else 'side'] += 1
                assert p[home[y]] == costs[z[1]]
                for b in z[1] & w:
                    assert b <= p[home[b]] <= p[home[y]] < y
        assert len({s for y, (i, s) in chosen.items() if y in sets[v] and i > v}) <= 1
    assert sum(checked.values()) == len(chosen)
    return checked


def jobs(t):
    slots = set(range(4*t-1))
    windows = [set(range(2*i, 2*i+2*t+1)) for i in range(t)]
    for i, s in enumerate(windows):
        assert 2*t in s
        for x in s:
            for z in (slots-s) | {None}:
                used = {x}
                for j, window in enumerate(windows):
                    if i == j:
                        continue
                    candidates = window - s - used - {z}
                    a = min(candidates) if j < i else max(candidates)
                    used.add(a)
                assert len(used) == t


if __name__ == '__main__':
    total = Counter()
    for _ in range(500):
        total.update(check(rng.randint(5, 64), rng.randint(1, 5),
                           rng.choice(['mixed', 'star', 'comb'])))
    for t in range(1, 14):
        jobs(t)
    assert total['path'] > 0 and total['side'] > 0
    print('500 trees and 13 job instances passed', dict(total))
