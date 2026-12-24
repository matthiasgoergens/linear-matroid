"""Enumerate cell cuts and check Gaussian bounds without sampling normals."""
from itertools import combinations, product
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
