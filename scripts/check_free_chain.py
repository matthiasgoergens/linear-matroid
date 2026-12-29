"""Finite checks for FREE_CHAIN.md, with nontrivial intermediate bad masks."""
from collections import Counter
from random import Random

from check_drop_merge import bits, greedy, subsets
from check_ideal_drops import slack_graph

rng = Random(78213)
stats = Counter()


def topo(keys, req, priority):
    keys = set(keys)
    out = []
    while keys:
        x = min((x for x in keys if all((y, x) not in req for y in keys)), key=priority)
        out.append(x)
        keys.remove(x)
    return out


def close(edges, keys):
    edges = set(edges)
    for z in keys:
        edges.update([(x, y) for x, a in edges if a == z for b, y in edges if b == z])
    assert not any(x == y for x, y in edges)
    return edges


def run():
    keys = [1 << i for i in range(8)]
    rng.shuffle(keys)
    c = keys[::3]
    m = [x for x in keys if x not in c]
    p = close([(x, y) for x in keys for y in keys if keys.index(x) < keys.index(y)
               and ((x in c and y in c) or rng.randrange(8) == 0)], keys)
    rows = [({x: rng.randrange(5) for x in keys}, rng.randrange(1, 20)) for _ in range(3)]
    f = {s: sum(min(cap, sum(w[x] for x in bits(s))) for w, cap in rows)
         for s in subsets(255) if all(not s & y or s & x for x, y in p)}
    true = greedy(f, keys)
    bad = set(m)
    certified = set(p)
    graphs = [slack_graph(f, keys)[1]] * 2
    for _ in range(3):
        newly = {x for x in sorted(bad) if rng.randrange(2)}
        bad -= newly
        certified = close(certified | {(z, x) for z, x in graphs[0] if z in c and x in newly}
                          | {(x, z) for x, z in graphs[1] if z in c and x in newly}, keys)
        for side in range(2):
            order = keys[::-1] if side else keys
            chain = c[::-1] if side else c
            rel = {(y, x) for x, y in p} if side else p
            cert = {(y, x) for x, y in certified} if side else certified
            slots = {x: sum(order.index(z) < order.index(x) for z in chain) for x in m}
            raw = {x: slots[x] if x in bad else sum((z, x) in cert for z in chain) for x in m}
            gap = {x: min(raw[y] for y in m if x == y or (x, y) in rel) for x in m}
            stats['propagated'] += sum(gap[x] < raw[x] for x in m)
            assert all(gap[x] == raw[x] for x in m if x not in bad)
            public = topo(m, rel, int)
            ref = []
            for i in range(len(c)+1):
                ref.extend(x for x in public if gap[x] == i)
                if i < len(c):
                    ref.append(chain[i])
            if side:
                ref.reverse()
            assert all(greedy(f, ref)[z] == true[z] for z in c)
            graphs[side] = slack_graph(f, ref)[1]
            stats['references'] += 1
        q = close(p | {(z, x) for z, x in graphs[0] if z in c}
                  | {(x, z) for x, z in graphs[1] if z in c}, keys)
        # Check all contexts of every chain key on this augmented poset.
        for z in c:
            for s in f:
                if s & z or any((s | z) & y and not s & x and x != z for x, y in q):
                    continue
                if any(s & y and x == z for x, y in q):
                    continue
                assert f[s | z] - f[s] == true[z]
                stats['contexts'] += 1
        w = set(keys) - bad
        assert all((x, y) in certified for x, y in q if x in w and y in w)
        base = topo(w, certified, lambda _: rng.random())
        late = topo(keys, q, lambda x: (min([base.index(y) for y in base
                    if x == y or (x, y) in q] + [len(base)]), x in w, x))
        assert [x for x in late if x in w] == base
        assert all(greedy(f, late)[z] == true[z] for z in c)
        stats['lifts'] += 1
        stats['distinct graphs'] += graphs[0] != graphs[1]


if __name__ == '__main__':
    for _ in range(1000):
        run()
    print(dict(stats))
