"""Exercise stopped flat searches on small matroids and coverage functions."""
from collections import Counter
from itertools import permutations, combinations
from check_span_forecast import bits, matroids


def parts(f, a, s):
    if not s:
        return
    t = (s-1) & s
    while t:
        if f[a | t] + f[a | (s ^ t)] == f[a] + f[a | s]:
            yield from parts(f, a, t)
            yield from parts(f, a, s ^ t)
            return
        t = (t-1) & s
    yield s


def test(f, n, stats):
    whole = (1 << n) - 1
    rows = []
    for perm in permutations(range(n)):
        w = {1 << x: i+1 for i, x in enumerate(perm)}
        order = sorted(w, key=w.get)
        t, gains, p = {}, {}, 0
        for x in order:
            gains[x] = f[p | x] - f[p]
            p |= x
            for y in w:
                if f[p | y] == f[p]:
                    t.setdefault(y, w[x])
        rows.append((w, t, gains))
    # Unit-width terminal buckets, rank cutoff one, no initial loops.
    root = sum(x for x in bits(whole) if f[x])
    for w, t, gains in rows:
        weights = [1]*len(rows)
        truth = next(i for i, row in enumerate(rows) if row[0] == w)
        lo, hi = {x: 0 for x in w}, {x: n for x in w}
        paid = set()

        def walk(a, s, l, u):
            for x in bits(s):
                assert l <= t[x] <= u
                for j in range(l, u+1):
                    p = a | sum(y for y in bits(s) if w[y] <= j)
                    assert (t[x] <= j) == (f[p | x] == f[p])
            if l == u or f[a | s] - f[a] <= 1:
                p = a
                for x in sorted(bits(s), key=w.get):
                    assert gains[x] == f[p | x] - f[p]
                    p |= x
                if l == u:
                    assert all(gains[x] == 0 for x in bits(s) if w[x] > l)
                return
            z = (l+u)//2
            while True:
                p = a | sum(y for y in bits(s) if hi[y] <= z)
                flat = sum(y for y in bits(s) if f[p | y] == f[p])
                candidates = [y for y in bits(s ^ flat) if lo[y] < z]
                if not candidates:
                    break
                x = min(candidates, key=lambda y: (lo[y], y))
                assert x not in paid and lo[x] < t[x] and z < hi[x]
                mass = sum(weights)
                q, r = l, u
                active = [(i, row[1][x]) for i, row in enumerate(rows) if weights[i]]
                while True:
                    m = (q+r)//2
                    left = [(i, b) for i, b in active if b <= m]
                    right = [(i, b) for i, b in active if b > m]
                    size = lambda group: sum(weights[i] for i, _ in group)
                    if size(left) >= size(right):
                        active, r = left, m
                    else:
                        active, q = right, m+1
                    # Stop if the continuing mass is small. Compute the
                    # continuation by replaying the hypothetical partitions.
                    def continues(i):
                        d, e, c, h = l, u, a, s
                        while (d, e) != (q, r):
                            cut = (d+e)//2
                            low = sum(y for y in bits(h) if rows[i][1][y] <= cut)
                            if low & x:
                                h, e = low, cut
                            else:
                                c, h, d = c | low, h ^ low, cut+1
                            h = next(v for v in parts(f, c, h) if v & x)
                            if f[c | h] - f[c] <= 1:
                                return False
                        return d < e
                    subtree = {i for i, _ in active}
                    cont = {i for i in subtree if continues(i)}
                    assert 4*sum(weights[i] for i in subtree) > mass
                    if 2*sum(weights[i] for i in cont) <= mass:
                        break
                    active = [(i, b) for i, b in active if i in cont]
                if w[x] < q:
                    hi[x] = min(hi[x], q-1)
                    discount = set()
                    for i in subtree:
                        weights[i] = 0
                    stats['left'] += 1
                elif w[x] > r:
                    lo[x] = max(lo[x], r)
                    discount = subtree
                    stats['right'] += 1
                else:
                    lo[x], hi[x] = max(lo[x], q-1), min(hi[x], r)
                    discount = set(range(len(rows))) - cont
                    stats['hit'] += 1
                if truth in discount:
                    paid.add(x)
                for i in range(len(weights)):
                    if i not in discount:
                        weights[i] *= 2
                assert weights[truth] and 4*sum(weights) <= 7*mass
            assert flat == sum(x for x in bits(s) if t[x] <= z)
            stats['early'] += sum(w[x] > z for x in bits(flat))
            for i, row in enumerate(rows):
                if sum(x for x in bits(s) if row[1][x] <= z) != flat:
                    weights[i] = 0
            for v in parts(f, a, flat):
                walk(a, v, l, z)
            for v in parts(f, a | flat, s ^ flat):
                walk(a | flat, v, z+1, u)

        for comp in parts(f, 0, root):
            walk(0, comp, 1, n)
        stats['orders'] += 1


if __name__ == '__main__':
    stats = Counter()
    for f in matroids(4):
        test(f, 4, stats)
    for sets in combinations(range(1, 16), 3):
        test([sum(bool(s & x) for s in sets) for x in range(16)], 4, stats)
    print(stats)
