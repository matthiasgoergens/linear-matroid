"""Check every marked label on mixed-pop trees, including thin batches."""
from random import Random
from local_pivots import Local, sample
from two_sided import Node, evaluate, reverse


def build(rng, xs, h, close=True):
    if h == 1:
        children = ()
    else:
        a, b = sorted(rng.choices(range(len(xs)+1), k=2))
        l = rng.randrange(1, h)
        if l == h-1:
            b = a
        children = (build(rng, xs[:a], l, False),)
        if b != a:
            children += (build(rng, xs[a:b], h-l-1, False),)
        xs = xs[b:]
    n = len(xs) + sum(c.live for c in children)
    k = rng.randrange(n+1)
    return Node(children, tuple(xs), k, n-k if close else rng.randrange(n-k+1))


def check():
    rng = Random(720)
    passes = 0
    for i in range(600):
        n = rng.randrange(120 if i < 500 else 5000)
        xs = list(range(n))
        rng.shuffle(xs)
        weights = [rng.randrange(1+n//4) for _ in xs]
        key = lambda x: (weights[x], x)
        t = build(rng, xs, rng.randrange(1, 10))
        g = rng.choice([1, 2, 3, 7, 13, 100, max(1, int(n**0.5))])
        for u in (t, reverse(t)):
            cert = {}
            small = sample(u, g, key, cert)
            assert small.live == 0
            marked = [x for y in evaluate(small, key)[0] for x in cert[y]]
            assert len(set(marked)) == len(marked)
            assert set(marked) <= set(evaluate(u, key)[0])
        solver = Local(weights)
        assert solver.solve(t, g if i % 3 else None) == set(evaluate(t, key)[2])
        passes += solver.passes
    for g in [16, 100]:
        # Force a recursive pass inside the sample, even for 1% pivots.
        n = 16*g*g
        t = Node((), tuple(range(n)), n//2, n//2)
        weights = [rng.randrange(n) for _ in range(n)]
        solver = Local(weights)
        assert solver.solve(t, g, recurse=True) == set(evaluate(t, key)[2])
        assert solver.passes >= 2
    print('600 trees, 1200 certificate checks,', passes, 'pruning passes')
    assert passes > 0


if __name__ == '__main__':
    check()
