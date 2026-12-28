"""Enumerate cell cuts and check Gaussian bounds without sampling normals."""
from itertools import combinations, permutations, product
from math import log, pi, sqrt
from random import Random
from statistics import NormalDist

from check_batch_repair import scan, vamos
from check_boundary import greedy


def check(rank, n, bits, scales, rng):
    e = set(range(n))
    k = len(scales)
    masks = [{x for x in e if i in bits[x]} for i in range(k)]
    width = [rank(a) + rank(e-a) - rank(e) for a in masks]
    cells = [{x for x in e if bits[x] == key} for key in set(bits)]
    normal = NormalDist()
    uniform = len(set(map(len, bits))) == 1
    vectors = [tuple(rng.randint(-2, 2) for _ in range(3)) for _ in masks]
    def norm(v):
        return sqrt(sum(t*t for t in v))
    points = [tuple(sum(vectors[i][j] for i in row) for j in range(3))
              for row in bits]
    def dist(x, y):
        return norm(a-b for a,b in zip(points[x], points[y]))

    def transport(b, c, cut):
        slack = [rank(m) - (len(b&m)+len(c&m))/2 for m in masks]
        cap = sqrt(2*pi)*sum(norm(v)*w*normal.pdf(normal.inv_cdf(q/w))
                             for v,w,q in zip(vectors,width,slack) if 0 < q < w)
        pairings = [list(zip(sorted(b-c), p)) for p in permutations(c-b)]
        assert min(sum(dist(x,y) for x,y in p) for p in pairings) <= cap+1e-9
        if uniform:
            active = sum(q > 0 for q in slack)
            bound = sum(slack)*sqrt(4*pi*log(max(1, active)))
            assert min(sum(sqrt(len(bits[x]^bits[y])) for x,y in p)
                       for p in pairings) <= bound+1e-9
        if cut:
            for scale in (1, 3, 6):
                near = max(sum(dist(x,y) < scale for x,y in p) for p in pairings)
                assert len(b-c) <= near+cap/scale+1e-9

    transport(scan(rank, set(), rng.sample(range(n), n)),
              scan(rank, set(), rng.sample(range(n), n)), False)
    count = 0
    for flags in product([False, True], repeat=len(cells)-1):
        r = set().union(*(c for c, flag in zip(cells, flags) if flag))
        if not r:
            continue
        t = e-r
        order = rng.sample(range(n), n)
        b = scan(rank, set(), sorted(order, key=lambda x: x in t))
        c = scan(rank, set(), sorted(order, key=lambda x: x in r))
        d = rank(r) + rank(t) - rank(e)
        assert b-c <= r and c-b <= t and len(b-c) == d
        transport(b, c, True)
        assert d == len(b&r) - len(c&r)
        p = [rank(a) - (len(b&a)+len(c&a))/2 for a in masks]
        diffs = [bits[x]^bits[y] for x in r for y in t]
        h = min(sum(scales[i]**2 for i in diff) for diff in diffs)
        rhs = sum(s*w*normal.pdf(normal.inv_cdf(q/w))
                  for q,w,s in zip(p,width,scales) if 0 < q < w)
        assert d*sqrt(h/(2*pi)) <= rhs+1e-9
        if uniform:
            s = sum(p)
            m = sum(q > 0 for q in p)
            assert m <= min(k, 2*s)
            assert d <= s*sqrt(4*pi*log(max(1, m))/min(map(len, diffs)))+1e-9
        count += 1
    return count


if __name__ == '__main__':
    rng = Random(410)
    count = 0
    for j in range(500):
        n = 8
        if j % 3:
            dim = rng.randint(2, 6)
            cols = [rng.randrange(1 << dim) for _ in range(n)]
            def rank(a):
                return len(greedy(cols, (), a))
        else:
            rank = vamos
        k = rng.randint(2, 9)
        choices = list(combinations(range(k), rng.randint(1,k-1)))
        bits = [frozenset(rng.choice(choices) if j%2 else
                          rng.sample(range(k), rng.randint(0,k))) for _ in range(n)]
        count += check(rank, n, bits, [rng.randint(1,5) for _ in range(k)], rng)
    print(count, 'complementary cut pairs on 500 binary and Vámos inputs')
