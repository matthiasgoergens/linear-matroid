"""Exhaust all cover extensions and all choices of the next ready flip."""
from collections import Counter
from itertools import permutations
from random import Random

from check_drop_merge import bits, greedy, subsets
from check_future_trees import rank
from check_shore_layers import square_cover


def check(f, keys, w, stats):
    full = sum(keys)
    m = w.bit_count()
    c = full ^ w
    pred = {x:full for x in keys}
    largest = {}
    for s in f:
        for x in bits(s):
            pred[x] &= s ^ x
        largest[s & w] = largest.get(s & w, 0) | s
    initial = sum(x for x,b in greedy(f, keys).items() if b)
    paths = {}
    for pi in permutations(bits(w)):
        path = tuple(sum(pi[:j]) for j in range(m+1))
        if not all(i in largest for i in path):
            continue
        order = sorted(keys, key=lambda x: (
            next(j for j,i in enumerate(path) if largest[i] & x), bool(c & x)))
        paths[path] = sum(x for x,b in greedy(f, order).items() if b)

    def table(forecast, traces):
        h, t = {}, {}
        for s,r in f.items():
            i = s & w
            if i not in traces:
                continue
            score = r - (s & forecast).bit_count()
            if i not in h or score < h[i]:
                h[i], t[i] = score, s
            elif score == h[i]:
                t[i] |= s
        return h, t

    def visit(path, traces, forecast, before, used):
        h, t = table(forecast, traces)
        g = {j ^ i:h[j]-h[i] for i,j in zip(path,path[1:])}
        if before is None:
            traces = {i for i in traces if h[i] == h[0] + sum(g[x] for x in bits(i))}
        else:
            assert h == before
        def meet(cond):
            mask = w
            for i in traces:
                if cond(i):
                    mask &= i
            return mask
        ready = []
        for x in bits(c):
            j = meet(lambda i: not pred[x] & w & ~i)
            if not t[j] & x and not pred[x] & ~t[j]:
                ready.append((x,j))
        assert (forecast ^ initial).bit_count() <= 2*m
        if not ready:
            assert all(t[i] == largest[i] for i in traces)
            assert all(not c & (paths[path] ^ b) for p,b in paths.items() if set(p) <= traces)
            stats['terminal paths'] += 1
        for x,j in ready:
            assert not forecast & x and f[t[j] | x] > f[t[j]]
            d = meet(lambda i: t[i] & x)
            assert d & ~j
            owner = next(b ^ a for a,b in zip(path,path[1:]) if not d & ~b)
            next_traces = {i for i in traces if not i & owner or not d & ~i}
            new = {i:h[i]-bool(i & owner) for i in next_traces}
            charged = 0
            if not paths[path] & x:
                assert owner & pred[x]
                for z in bits(d & ~j):
                    u = 0
                    for i in traces:
                        if not i & z:
                            u |= i
                    if d & ~(u|z):
                        continue
                    s = t[u] | pred[z]
                    assert s in f and s | z in f and not s & x
                    assert f[s | x] > f[s] and f[s | z | x] == f[s | z]
                    assert not z & used
                    assert all(b & z for p,b in paths.items() if set(p) <= next_traces)
                    assert any(not b & z for p,b in paths.items() if set(p) <= traces)
                    charged |= z
                assert charged
                stats['losses'] += 1
                stats['multiple losses'] += bool(used)
            stats['flips'] += 1
            visit(path, next_traces, forecast | x, new, used | charged)

    for path in paths:
        stats['orders'] += 1
        visit(path, set(largest), initial, None, 0)


def main():
    rng = Random(2493)
    stats = Counter()
    n = 6
    keys = list(bits((1 << n)-1))
    for i in range(400):
        pred = {}
        for x in keys:
            pred[x] = 0
            for y in bits(x-1):
                if not rng.randrange(4):
                    pred[x] |= pred[y] | y
        cols = {x:rng.randrange(16) for x in keys}
        cap = rng.randrange(1,n)
        f = {s:rank(cols[x] for x in bits(s)) if i % 2 else min(cap,s.bit_count())
             for s in subsets(sum(keys)) if all(not pred[x] & ~s for x in bits(s))}
        w = min((s for s in subsets(sum(keys)) if square_cover(f, sum(keys) ^ s)),
                key=int.bit_count)
        check(f, keys, w, stats)
        dual = {s ^ sum(keys):r + (s ^ sum(keys)).bit_count() - f[sum(keys)]
                for s,r in f.items()}
        check(dual, keys[::-1], w, stats)
    print(dict(stats))


if __name__ == '__main__':
    main()
