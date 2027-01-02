"""Check pair search and its use for deadline probes on binary matroids."""
from itertools import product, permutations
from random import Random
from pair_route import pairs
from check_third_deadline import greedy, samples
from check_deadline_probe import coords


def test(rows, targets, order, rng):
    weights = {c: i for i, c in enumerate(order)}
    def least(batch):
        return [min(s, key=weights.get) for s in batch]
    def greatest(batch):
        return [max(s, key=weights.get) for s in batch]
    ans = pairs(rows, targets, list(weights.keys())[::-1], least, greatest, rng)
    for q, (a, b) in zip(targets, ans, strict=True):
        def score(i, j):
            return next((k for k, c in enumerate(order)
                         if rows[i][c] ^ rows[j][c] != q[c]), len(order))
        assert score(a, b) == max(score(i, j) for i in range(len(rows))
                                  for j in range(i+1)), (rows, q, order, a, b)
    return ans


def deadlines(v, k, order, rng):
    n = len(v)
    p = {x: i for i, x in enumerate(order)}
    old = p.copy()
    for x in range(k, n):
        old[x] = min(p[x], sorted([p[y] for y in range(k) if v[x] >> y & 1] + [n]*3)[2])
    priority = {x: (old[x], x < k, x) for x in order}
    basis = sorted(greedy(v, sorted(order, key=priority.get, reverse=True)), key=priority.get)
    def row(x):
        s = coords(v, basis, x)
        return tuple(int(a in s) for a in basis)
    rows = [(0,)*k] + [row(x) for x in range(k)]
    targets = [row(x) for x in range(k, n)]
    result = test(rows, targets, range(k), rng)
    def deadline(x, pair):
        force = {z-1 for z in pair if z}
        for t in range(p[x], old[x]-1, -1):
            pool = force | {i for i in order if old[i] >= t}
            if len(greedy(v, pool)) == len(greedy(v, pool | {x})):
                return t
    for x, pair in enumerate(result, k):
        assert deadline(x, pair) == max(deadline(x, (a,b))
                                        for a in range(k+1) for b in range(a+1))


if __name__ == '__main__':
    from itertools import islice
    rng = Random(122)
    cube = list(product(range(2), repeat=3))
    count = 0
    for mask in range(1, 256):
        rows = [x for i, x in enumerate(cube) if mask >> i & 1]
        for order in permutations(range(3)):
            last = 1
            for j in range(1, 4):
                now = len({tuple(x[c] for c in order[:j]) for x in rows})
                if now > last + 1:
                    break
                last = now
            else:
                test(rows, cube, order, rng)
                count += 1
    print(count, 'single-split cube tables with all queries')
    for v, k, order in islice(samples(), 1000):
        deadlines(v, k, order, rng)
    print('1000 binary deadline instances passed')
