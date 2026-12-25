"""Check two opposite stride samples on one compressed quota tree.

Use sorting as a reference for each subsolve. This checks the retained IDs
and size bounds, without implementing the comparison graph oracle.
"""
from math import isqrt
from random import Random

from check_two_sided import tree
from two_sided import Node, batch, evaluate, prune, reverse


def batches(t):
    return 1 + sum(batches(c) for c in t.children)


def marks(t, key, a, n, h):
    witnesses = {}

    def sample(u):
        children = tuple(sample(c) for c in u.children)
        xs = sorted(u.xs, key=key)
        for i in range(0, len(xs), a):
            witnesses[xs[i]] = xs[max(0, i-a+1):i+1]
        reps = tuple(xs[::a])
        lo = u.lo // a
        live = (u.live + a - 1) // a
        hi = sum(c.live for c in children) + len(reps) - lo - live
        return Node(children, reps, lo, hi)

    small = sample(t)
    assert small.live == 0 and small.n <= 19*n
    assert a*small.n <= t.n + (a-1)*h
    rejected = evaluate(small, key)[0]
    marked = [x for y in rejected for x in witnesses[y]]
    assert len(marked) == len(set(marked))
    assert t.rejects <= a*len(rejected) + (a-1)*h
    assert a*len(rejected) <= len(marked) + (a-1)*h
    return set(marked)


def check(t, weights, n):
    def key(x):
        return weights[x], x

    def dual(x):
        return -weights[x], -x

    assert t.live == 0 and len(set(weights)) == n
    a = max(2, (t.n+n-1)//n)
    assert t.n > a*a
    compressed = batch(t, a*a, key)
    h = batches(compressed)
    assert h*a*a <= 18*t.n
    rejects, live, accepts = map(set, evaluate(t, key))
    assert (rejects, live, accepts) == tuple(map(set, evaluate(compressed, key)))
    left = marks(compressed, key, a, n, h)
    right = marks(reverse(compressed), dual, a, n, h)
    assert left <= rejects and right <= accepts
    residual = reverse(prune(reverse(prune(t, left)), right))
    assert residual.live == 0 and residual.n <= 4*(a-1)*h
    assert residual.n <= 72*n
    low, mid, high = map(set, evaluate(residual, key))
    assert (left | low, mid, right | high) == (rejects, live, accepts)
    return a


def test():
    rng = Random(78316)
    strides = set()
    for i in range(1000):
        length = rng.randrange(16, 300)
        max_stride = isqrt(length-1)
        n = rng.randrange((length+max_stride-1)//max_stride, length+1)
        ids = rng.sample(range(length), length)
        weights = list(range(n)) + [rng.randrange(n) for _ in range(length-n)]
        rng.shuffle(weights)
        u = tree(rng, ids, i % 2) if i % 3 else Node((), tuple(ids))
        lo = rng.randrange(u.live+1)
        strides.add(check(Node((u,), (), lo, u.live-lo), weights, n))
    # Large strides, including a residual bound smaller than the input.
    for a in (32, 80, 100):
        n = 2*a+1
        length = n*a
        weights = [i % n for i in range(length)]
        rng.shuffle(weights)
        u = tree(rng, list(range(length)))
        strides.add(check(Node((u,), (), u.live//2, u.live-u.live//2), weights, n))
    print(f'1003 cases passed with strides {sorted(strides)}')


if __name__ == '__main__':
    test()
