"""Deterministic stress checks for scripts/two_sided.py. Run with python3 -B."""
from random import Random
from itertools import combinations
from two_sided import Node, Solver, batch, evaluate, quota, sample, prune, reverse


def tree(rng, xs, skew=False):
    if len(xs) <= 5:
        cs = ()
    else:
        i = rng.randrange(1, min(len(xs), 6) if skew else len(xs))
        cs = (tree(rng, xs[:i]), tree(rng, xs[i:], skew))
        xs = ()
    n = len(xs) + sum(c.live for c in cs)
    k = rng.randrange(n+1)
    return Node(cs, tuple(xs), rng.randrange(k+1), n-k)


def feasible(t, chosen):
    k = sum(x in chosen for x in t.labels())
    return t.accepts <= k <= t.n - t.rejects and all(feasible(c, chosen) for c in t.children)


def check(rng, n, B, skew):
    xs = list(range(n))
    rng.shuffle(xs)
    w = [rng.randrange(1 + n//2) for _ in xs]
    def key(x):
        return w[x], x
    u = tree(rng, xs, skew)
    a = rng.randrange(u.live+1)
    k = u.accepts + a
    t = quota((u,), (), k, k)
    answer = set(evaluate(t, key)[2])
    if n <= 12:
        assert feasible(t, answer)
        assert sum(w[x] for x in answer) == max(sum(w[x] for x in s)
            for s in combinations(xs, k) if feasible(t, set(s)))
    def check_pass(p):
        left, mid, right = map(set, evaluate(p, key))
        q = batch(p, B, key)
        assert (left, mid, right) == tuple(map(set, evaluate(q, key)))
        cert = {}
        sm = sample(q, key, cert)
        assert sm.live == (p.live+3)//4
        rejected = evaluate(sm, key)[0]
        marked = [x for y in rejected for x in cert[y]]
        assert len(marked) == len(set(marked)) and set(marked) <= left
        if not mid:
            rest = prune(p, set(marked))
            assert rest.live == 0 and set(evaluate(rest, key)[2]) == right
    check_pass(u)
    check_pass(t)
    check_pass(reverse(t))
    solver = Solver(w, B)
    assert solver.solve(t) == answer
    if B >= 1408:
        assert solver.comparisons <= 8*B*n
    return solver.passes, solver.fallbacks, solver.comparisons


if __name__ == '__main__':
    rng = Random(19345)
    for n in range(13):
        for _ in range(30):
            check(rng, n, 3, False)
    print("390 brute-force checks passed")
    passes = falls = 0
    for i in range(500):
        p, f, _ = check(rng, rng.randrange(20, 180), rng.randrange(3, 17), i % 2)
        passes += p
        falls += f
    print("500 small-block cases passed", passes, "passes,", falls, "small-block fallbacks")
    for n in (1409, 4096, 10000):
        print(n, check(rng, n, 1408, False))
