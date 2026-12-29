"""All extensions with endpoint and intermediate deadlines on small seeded instances."""
from collections import Counter, defaultdict
from itertools import permutations
from random import Random

from check_drop_merge import bits, greedy, subsets
from check_future_trees import rank
from check_shore_layers import square_cover


def check(f, w, v, orders, stats):
    full = sum(v)
    c = full ^ w
    losers = sum(x for x in bits(c) if not v[x])
    pred = {x: full for x in v}
    for s in f:
        for x in bits(s):
            pred[x] &= s ^ x
    links = [(y,x) for x in bits(losers) for y in bits(losers & pred[x])
             if not any(pred[z] & y for z in bits(pred[x] & (losers | w)))]
    covers = [a for a in subsets(losers) if all(a & (x | y) for y,x in links)]
    size = min(map(int.bit_count, covers))
    systems = set()
    for a in covers:
        if a.bit_count() == size:
            systems.add(tuple((y, pred[y if y & a else x] & w) for y,x in links))
    # Also use an internal point of each inclusion interval if possible.
    mid = []
    for y,x in links:
        extra = pred[x] & w & ~pred[y]
        mid.append((y, (pred[y] & w) | (extra & -extra)))
        stats['strict interiors'] += extra.bit_count() > 1
    systems.add(tuple(mid))
    for deadlines in systems:
        stats['systems'] += 1
        stats['anchored'] += bool(deadlines)
        groups = defaultdict(int)
        for pi in orders:
            prefix = 0
            trace = [0]
            for x in pi:
                if w & x:
                    prefix |= x
                    trace.append(prefix)
            owners = tuple(next((z for z in reversed(pi) if subset & z), 0)
                           for _,subset in deadlines)
            legal = {s: r for s,r in f.items() if all(
                not (s & t) or not (subset & ~s)
                for (_,subset),t in zip(deadlines, owners))}
            scores = {s: r - sum(v[x] for x in bits(s)) for s,r in legal.items()
                      if all((t and not s & t) or s & y
                             for (y,_),t in zip(deadlines, owners))}
            h = {}
            for s,t in scores.items():
                h[s & w] = min(t, h.get(s & w, t))
            g = {j ^ i: h[j]-h[i] for i,j in zip(trace, trace[1:])}
            assert sum(map(abs, g.values())) <= 2*w.bit_count()
            # The empty trace may already have a nonempty lift.
            tight = tuple(sorted(s for s,t in scores.items()
                                 if t == h[0] + sum(g[x] for x in bits(s & w))))
            truth = greedy(f, pi)
            groups[tight, owners] |= sum(x for x in bits(losers) if truth[x])
        for (tight, owners), possible in groups.items():
            # Refine one maximal tight chain, with public ties.
            req = {x: full for x in v}
            lifts = defaultdict(int)
            for s in tight:
                lifts[s & w] |= s
                for x in bits(s):
                    req[x] &= s
            base = greedy(f, sorted(v, key=lambda x: req[x].bit_count()))
            # v iteration is topological, including on the dual.
            assert all(sum(base[x] - v[x] for x in bits(s)) ==
                       f[s] - sum(v[x] for x in bits(s)) for s in tight)
            charged = set()
            assert possible.bit_count() <= 2*w.bit_count()
            for x in bits(possible):
                if base[x]:
                    continue
                i = w
                for j in lifts:
                    if not pred[x] & w & ~j:
                        i &= j
                assert i in lifts and not lifts[i] & x
                d = req[x] & w
                for y in bits(d & ~i):
                    u = 0
                    for j in lifts:
                        if not j & y:
                            u |= j
                    if d & ~(u | y):
                        continue
                    s = lifts[u]
                    assert u | y in lifts and lifts[u | y] & x
                    assert not s & x and not pred[x] & ~s
                    assert f[s | x] > f[s]
                    # The step may require other labels before y.
                    b = s | pred[y]
                    assert b in f and b | y in f and not b & x
                    assert f[b | x] > f[b] and f[b | y | x] == f[b | y]
                    assert y not in charged
                    charged.add(y)
                    break
                else:
                    raise AssertionError('no pivot')
            stats['answers'] += 1
            stats['pivots'] += len(charged)
            stats['anchored pivots'] += len(charged) if deadlines else 0
        stats['orders'] += len(orders)


def main():
    rng = Random(1432)
    stats = Counter()
    n = 6
    full = (1 << n)-1
    keys = list(bits(full))
    for i in range(240):
        pred = {}
        for x in keys:
            pred[x] = 0
            for y in bits(x-1):
                if not rng.randrange(4):
                    pred[x] |= pred[y] | y
        cols = {x: rng.randrange(16) for x in keys}
        cap = rng.randrange(1, n)
        f = {s: rank(cols[x] for x in bits(s)) if i % 2 else min(cap, s.bit_count())
             for s in subsets(full) if all(not pred[x] & ~s for x in bits(s))}
        w = min((s for s in subsets(full) if square_cover(f, full ^ s)), key=int.bit_count)
        orders = [pi for pi in permutations(keys) if all(sum(pi[:j]) in f for j in range(n))]
        v = greedy(f, rng.choice(orders))
        check(f, w, {x:v[x] for x in keys}, orders, stats)
        dual = {s ^ full: r + (s ^ full).bit_count() - f[full] for s,r in f.items()}
        check(dual, w, {x:1-v[x] for x in reversed(keys)}, [p[::-1] for p in orders], stats)
    # A chain of outside labels with two additional prerequisites
    # between consecutive deadlines, all outside labels predicted to lose.
    pred = {1:0, 2:0, 4:0, 8:0, 16:0, 32:16|1|2, 64:16|32|15}
    f = {s:min(4,s.bit_count()) for s in subsets(127)
         if all(not pred[x] & ~s for x in bits(s))}
    orders = [pi for pi in permutations(pred) if all(sum(pi[:j]) in f for j in range(7))]
    check(f, 15, greedy(f, list(pred)), orders, stats)
    print(dict(stats))


if __name__ == '__main__':
    main()
