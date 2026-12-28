"""Hidden active prefix unions and local closure certificates over GF(2)."""
from collections import Counter
from random import Random

from check_prefix_unions import rank
from check_tree_prices import tree


def check(rng, n, d, k, helpers=False):
    columns = [rng.getrandbits(rng.randrange(1, 9)) for _ in range(n)]
    r = lambda s: rank(columns[x] for x in s)
    families = []

    def visit(t):
        if isinstance(t, int):
            return {t}
        lists = [[] for _ in range(d)]
        for child in t:
            rng.choice(lists).append(visit(child))
        rows = set()
        for _ in range(2*len(t)+1):
            rows.add(frozenset().union(*(s for line in lists
                                        for s in line[:rng.randrange(len(line)+1)])))
        families.append(rows)
        return set().union(*(s for line in lists for s in line))

    visit(tree(n, rng.choice(['mixed', 'star', 'comb'])))
    # Optionally give active components the same growing set of
    # previously revealed labels, as if those comparisons were free.
    extra = {x for x in range(n) if rng.randrange(5) == 0} if helpers else set()
    price = list(range(n))
    top = {}
    old = set()
    counts = Counter(instances=1)
    for t in range(-1, n):
        early = set(range(t+1))
        base = extra & early
        rows = set()
        for family in families:
            active = [s for s in family if r(base | s) - r(base | (s & early)) <= k]
            s = frozenset().union(*active)
            if s:
                rows.add(s)
                assert r(base | s) - r(base | (s & early)) <= d*k
                counts['above k'] += r(base | s) - r(base | (s & early)) > k
        now = {s for s in rows if not any(s < u for u in rows)}
        assert sum(map(len, now)) == len(set().union(*now))
        assert all(any(s <= u for u in now) for s in old)
        old = now
        for s in now:
            a = base | (s & early)
            for y in s - early:
                if price[y] > t and r(a | {y}) == r(a):
                    top[y] = s
                    price[y] = t
    live = {i for i in range(n) if price[i] == i}
    for y, s in top.items():
        t = price[y]
        base = extra & set(range(t+1))
        a = (s | base) & set(range(t+1))
        b = (a & live) | base
        counts['using premises'] += bool(base-s) and r((b & s) | {y}) > r(b & s)
        assert r(b) == r(a) == r(b | {y})
        assert len({price[z] for z in s if price[z] > t}) <= r(s | base) - r(a)
        counts['earlier losses removed'] += bool(a-b)
        counts['before full'] += r(s | base) > r(a)
        counts['rejections'] += 1
    return counts


if __name__ == '__main__':
    rng = Random(20851)
    total = Counter()
    for _ in range(500):
        total.update(check(rng, rng.randrange(6, 38), rng.randrange(1, 5), rng.randrange(4)))
    assert min(total[k] for k in ('above k', 'earlier losses removed', 'before full')) > 0
    print(dict(total))
    extra = Counter()
    for _ in range(500):
        extra.update(check(rng, rng.randrange(6, 38), rng.randrange(1, 5), rng.randrange(4), True))
    assert extra['using premises'] > 0
    print(dict(extra))
