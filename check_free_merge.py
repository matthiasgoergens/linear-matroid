"""Check free-product error and its exchange and matrix interpretations."""
from random import Random

from check_batch_repair import vamos


def rank_loss(r, h):
    """Max and min missed winners over orders by subset DP."""
    lo = [0]*len(r)
    hi = lo.copy()
    for s in range(1, len(r)):
        prev = [s ^ (1 << i) for i in range(s.bit_length()) if s >> i & 1]
        inc = [int(h[s] > h[p] and r[s] == r[p]) for p in prev]
        lo[s] = min(lo[p]+v for p, v in zip(prev, inc))
        hi[s] = max(hi[p]+v for p, v in zip(prev, inc))
    return lo[-1], hi[-1]


def masks(s):
    a = s
    while True:
        yield a
        if not a:
            break
        a = (a-1) & s


def rectangle(r, left):
    full = len(r)-1
    best = 0
    for b in range(full+1):
        if b.bit_count() != r[b] or r[b] != r[-1]:
            continue
        for omitted in masks(left & b):
            fixed = b ^ omitted
            loops = sum(r[fixed | (1 << j)] == r[fixed]
                        for j in range(full.bit_length()) if not ((left | b) >> j & 1))
            best = max(best, min(omitted.bit_count(), loops))
    return best


def verify(r, n, cut):
    a = (1 << cut)-1
    proxy = [min(r[x & a]+(x & ~a).bit_count(), r[x | a]) for x in range(1 << n)]
    d = max(x-y for x, y in zip(proxy, r))
    assert rank_loss(r, proxy) == (0, d)
    assert rectangle(r, a) == d
    return d


def tree(r, n):
    if n == 1:
        return r, 0
    cut = n//2
    a = (1 << cut)-1
    left, pl = tree(r[:a+1], cut)
    right, pr = tree([r[(y << cut) | a]-r[a] for y in range(1 << (n-cut))], n-cut)
    approx = [min(left[x & a] + (x >> cut).bit_count(), r[a]+right[x >> cut])
              for x in range(1 << n)]
    budget = pl+pr+verify(r, n, cut)
    assert rank_loss(r, approx)[1] <= budget
    return approx, budget


def dim(cols):
    pivots = {}
    for x in cols:
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        if x:
            pivots[x.bit_length()] = x
    return len(pivots)


def binary(cols):
    return [dim(x for i, x in enumerate(cols) if s >> i & 1)
            for s in range(1 << len(cols))]


def matrix(cols, cut):
    """Enumerate the right kernel and quotient it by the left span."""
    r = binary(cols)
    mask = (1 << cut)-1
    for s in range(1 << len(cols)):
        left = [x for i, x in enumerate(cols[:2*cut]) if s >> i & 1]
        right = [x for i, x in enumerate(cols) if i >= 2*cut and s >> i & 1]
        images = [0]
        for x in right:
            images += [y ^ x for y in images]
        quotient = dim(left+[x for x in images if not x & ~mask])-dim(left)
        u = cut-dim(left)
        v = len(right)-dim(x >> cut for x in right)
        proxy = min(r[s & ((1 << (2*cut))-1)] + len(right), r[s | ((1 << (2*cut))-1)])
        assert proxy-r[s] == min(u, v)-quotient


if __name__ == '__main__':
    rng = Random(1652)
    tree([vamos({i for i in range(8) if s >> i & 1}) for s in range(256)], 8)
    for _ in range(300):
        n = rng.randrange(2, 10)
        r = binary([rng.randrange(1 << (n//2)) for _ in range(n)])
        tree(r, n)
    for _ in range(100):
        m = rng.randrange(2, 6)
        cols = [x for j in range(m) for x in (1 << j, rng.randrange(1 << (j+1)))]
        matrix(cols, m//2)
    print('Vamos and 300 binary trees, all orders by DP. 100 triangular matrices, all subsets.')
