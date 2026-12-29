"""Check every cover order and both charging maps on small rank tables."""
from collections import Counter, defaultdict
from itertools import permutations
from random import Random

from check_drop_merge import bits, greedy, subsets
from check_future_trees import rank

rng = Random(31824)
stats = Counter()


def verify(f, full, w, v):
    m = w.bit_count()
    c = full ^ w
    slack = {s: r - sum(v[x] for x in bits(s)) for s, r in f.items()}
    h = {}
    for s, val in slack.items():
        h[s & w] = min(h.get(s & w, val), val)
    lifts = defaultdict(int)
    for s, val in slack.items():
        if val == h[s & w]:
            lifts[s & w] |= s
    outputs = set()
    for order in permutations(bits(w)):
        if not all(sum(order[:i]) in h for i in range(m)):
            continue
        g = greedy(h, order)
        stats['orders'] += 1
        assert sum(map(abs, g.values())) <= 2*m
        code = tuple(sorted(g.items()))
        if code in outputs:
            continue
        outputs.add(code)
        tight = {s for s in h if h[s] == sum(g[x] for x in bits(s))}
        contexts = [s for s in f if s & w in tight]
        charges = set()
        amb = 0
        for x in bits(c):
            legal = [s for s in contexts if not s & x and s | x in f]
            if len({f[s | x] - f[s] for s in legal}) == 1:
                continue
            amb += 1
            if v[x]:
                continue
            i = min(legal, key=int.bit_count) & w
            j = max(legal, key=int.bit_count) & w
            assert not lifts[i] & x and lifts[j] & x
            need = full
            for s in tight:
                if lifts[s] & x:
                    need &= s
            assert need & ~i
            for t in bits(need & ~i):
                a = max((s for s in tight if not s & t), key=int.bit_count)
                if need & ~(a | t):
                    continue
                assert a | t in tight
                assert not lifts[a] & x and lifts[a | t] & x
                assert all(s | x in f for s in contexts if s & w in (a, a | t) and not s & x)
                # Use the same prefix for all labels charging t.
                base = min((s for s in contexts if s & w == a | t), key=int.bit_count) ^ t
                assert base in f and not base & x
                assert f[base | x] > f[base] and f[base | t | x] == f[base | t]
                assert t not in charges
                charges.add(t)
                stats['pivots'] += 1
                break
            else:
                raise AssertionError('no maximal prerequisite')
        assert amb <= 2*m
        stats['vectors'] += 1
        stats['nonzero'] += any(g.values())


if __name__ == '__main__':
    for trial in range(250):
        n = 6
        full = (1 << n)-1
        keys = list(bits(full))
        req = {}
        for x in keys:
            req[x] = 0
            for y in req:
                if y != x and rng.randrange(4) == 0:
                    req[x] |= req[y] | y
        cols = {x: rng.randrange(1, 16) for x in keys}
        r = rng.randrange(1, n)
        f = {s: rank(cols[x] for x in bits(s)) if trial % 2 else min(r, s.bit_count())
             for s in subsets(full) if all(req[x] & ~s == 0 for x in bits(s))}
        v = greedy(f, keys)
        edges = set()
        for x in keys:
            for y in bits(req[x]):
                if not any(req[t] & y for t in bits(req[x])):
                    edges.add(x | y)
        for s in f:
            for x in bits(full ^ s):
                for y in bits(full ^ s ^ x):
                    if s | x in f and s | y in f and f[s | x] + f[s | y] > f[s] + f[s | x | y]:
                        edges.add(x | y)
        covers = [w for w in subsets(full) if all(e & w for e in edges)]
        w = min(covers, key=int.bit_count)
        if any(req[x] & ~w for x in bits(full ^ w)):
            stats['comparable'] += 1
        verify(f, full, w, v)
        dual = {full ^ s: r0 + (full ^ s).bit_count() - f[full] for s, r0 in f.items()}
        verify(dual, full, w, {x: 1-v[x] for x in keys})
    print(dict(stats))
