"""Compare the one-comparison filter with exhaustive comparison trees of depth one."""
from itertools import combinations, permutations
from random import Random

from check_boundary import greedy
from check_cyclic_split import subsets


def check(columns, pred):
    e = frozenset(pred)
    rank = {s: len(greedy(columns, (), s)) for s in subsets(e)}
    orders = []
    for seq in permutations(e):
        pos = {v: i for i, v in enumerate(seq)}
        if all(pos[u] < pos[v] for v in e for u in pred[v]):
            orders.append((pos, greedy(columns, (), seq)))

    def live(answers):
        return set.union(*answers)-set.intersection(*answers)

    unknown = live([g for _, g in orders])
    forced = {}
    for a, b in permutations(e, 2):
        answers = [g for pos, g in orders if pos[a] < pos[b]]
        if answers:
            forced[a, b] = unknown-live(answers)

    arcs = set()
    for rev in (False, True):
        p = {v: {u for u in e if v in pred[u]} for v in e} if rev else pred
        r = {s: len(s)+rank[e-s]-rank[e] for s in rank} if rev else rank
        for x in unknown:
            for y in e-{x}:
                if x in p[y] or y in p[x]:
                    continue
                s = frozenset(p[x] | p[y] | {y})
                if r[s] == r[s|{x}]:
                    arcs.add((x, y, x) if rev else (y, x, x))

    floor = len(unknown)
    for pos, g in orders:
        actual = set().union(*(v for (a,b),v in forced.items() if pos[a] < pos[b]))
        found = {x for a,b,x in arcs if pos[a] < pos[b]}
        assert actual == found
        assert all((x in g) == (x == a) for a,b,x in arcs if pos[a] < pos[b])
        floor = min(floor, len(found))

    def possible(drop):
        remaining = set(e)
        blockers = {v: pred[v] | {b for a,b,x in arcs if a == v and x not in drop} for v in e}
        while remaining:
            take = {v for v in remaining if not blockers[v] & remaining}
            if not take:
                return False
            remaining -= take
        return True

    k = next(i for i in range(len(unknown)+1)
             if any(possible(d) for d in combinations(unknown, i)))
    assert floor == k
    return len(orders), k


if __name__ == '__main__':
    rng = Random(311)
    count = positive = 0
    for _ in range(500):
        n = rng.randrange(2, 8)
        d = rng.randrange(1, n+1)
        cols = [rng.getrandbits(d) for _ in range(n)]
        rate = rng.random()
        pred = {}
        for v in range(n):
            p = {u for u in range(v) if rng.random() < rate}
            pred[v] = p.union(*(pred[u] for u in p))
        orders, k = check(cols, pred)
        count += orders
        positive += (k > 0)
    print('500 instances, completions and positive floors:', count, positive)
