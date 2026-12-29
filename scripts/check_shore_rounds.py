"""Adaptive deadline passes on small cover orders, with exact rank tables."""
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
    for s in f:
        for x in bits(s):
            pred[x] &= s ^ x
    u = {x:pred[x] & w for x in keys}
    v = greedy(f, keys)
    slack = {s:r - sum(v[x] for x in bits(s)) for s,r in f.items()}
    biggest = {}
    for s in f:
        biggest[s & w] = biggest.get(s & w, 0) | s
    early = {}
    for pi in permutations(bits(w)):
        path = tuple(sum(pi[:j]) for j in range(m+1))
        if not all(i in biggest for i in path):
            continue
        order = sorted(keys, key=lambda x: (
            next(j for j,i in enumerate(path) if biggest[i] & x), bool(c & x)))
        b = greedy(f, order)
        early[path] = sum(x for x in bits(c) if b[x])

    for path, answer in early.items():
        # Only charge non-principal prerequisite sets.
        anchored = {s for s in u.values() if not s or any(
            not s & ~(pred[y] | y) for y in bits(s))}
        history = []
        traces = set(biggest)
        while True:
            h, lift = {}, {}
            for s,val in slack.items():
                i = s & w
                if i not in traces:
                    continue
                if any(u[x] in anchored and not u[x] & ~i for x in bits(c & ~s)):
                    continue
                if i not in h or val < h[i]:
                    h[i], lift[i] = val, s
                elif val == h[i]:
                    lift[i] |= s
            assert h.keys() == traces
            g = {j ^ i:h[j]-h[i] for i,j in zip(path,path[1:])}
            assert sum(map(abs,g.values())) <= 2*m
            traces = {i for i in traces if h[i] == h[0] + sum(g[x] for x in bits(i))}
            exposed = set()
            for i in traces:
                s = lift[i]
                if history:
                    assert not history[-1][i] & ~s
                for x in bits(biggest[i] & ~s):
                    if pred[x] & ~s:
                        continue
                    assert not v[x] and f[s | x] > f[s]
                    exposed.add(x)
                    # Recover a strict chain backwards at this same trace.
                    z = x
                    for old in reversed(history):
                        t = old[i]
                        y = next(y for y in keys if pred[z] & y and not t & y)
                        assert not pred[y] & ~t and not v[y] and f[t | y] > f[t]
                        assert u[y] != u[z] and not u[y] & ~u[z]
                        z = y
                    assert len(history)+1 <= m-i.bit_count()
                    assert len(history)+2 <= u[x].bit_count()
            assert len(exposed) <= 2*m
            if not exposed:
                assert all(lift[i] == biggest[i] for i in traces)
                assert all(value == answer for q,value in early.items() if set(q) <= traces)
                for x in bits(c):
                    j = w
                    for i in traces:
                        if not u[x] & ~i:
                            j &= i
                    s = sum(y for y in bits(biggest[j] ^ x) if not pred[y] & x)
                    assert s & w == j
                    assert (f[s | x] > f[s]) == bool(answer & x)
                break
            new = {u[x] for x in exposed}
            assert not new & anchored
            anchored |= new
            for d in new:
                j = next(j for j in range(1,m+1) if not d & ~path[j])
                owner = path[j] ^ path[j-1]
                traces = {i for i in traces if not owner & i or not d & ~i}
            history.append(lift)
            stats['exposures'] += len(exposed)
        stats['orders'] += 1
        stats['updates ' + str(len(history))] += 1


def main():
    rng = Random(351)
    stats = Counter()
    n = 6
    keys = list(bits((1 << n)-1))
    for i in range(280):
        pred = {}
        for x in keys:
            pred[x] = 0
            for y in bits(x-1):
                if not rng.randrange(3):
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
    # Multiple successive exposures with strictly increasing prerequisites.
    for m in (5,6):
        w = (1 << m)-1
        pred = {x:0 for x in bits(w)}
        for i in range((m-1)//2):
            pred[1 << (m+i)] = (((1 << i)-1) << m) | ((1 << (i+2))-1)
        f = {s:min(m, s.bit_count()) for s in subsets(sum(pred))
             if all(not pred[x] & ~s for x in bits(s))}
        check(f, list(pred), w, stats)
    print(dict(stats))


if __name__ == '__main__':
    main()
