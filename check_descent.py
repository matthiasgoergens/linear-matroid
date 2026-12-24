"""Cross-check partial answers independently of the quarter bound."""
from random import Random
from check_local_pivots import build
from descent import Descent, weighted
from two_sided import Node, evaluate, reverse


def check(t, weights, g):
    key = lambda x: (weights[x], x)
    for s in (t, reverse(t)):
        rejects, _, accepts = evaluate(s, key)
        cert = {}
        sample = weighted(s, g, key, cert)
        order = sorted(cert, key=key)
        hits = evaluate(sample, dict(zip(order, range(len(order)))).__getitem__)[0]
        marked = [x for y in set(hits) for x in cert[y]]
        assert len(marked) == len(set(marked))
        assert set(marked) <= set(rejects)
        assert 4*(len(rejects)-len(marked)) <= s.n
        if s.n > 2304:
            assert Descent(weights).mark(s) <= set(rejects)
        solver = Descent(weights)
        assert solver.solve(s) == set(accepts)
        assert solver.comparisons <= 18432*s.n
    return solver.rounds


def staircase(n):
    t = Node()
    for i in range(0, n, 2):
        t = Node((t,), (i, i+1), 1)
    return Node((t,), (), 0, t.live)


if __name__ == '__main__':
    import sys
    sys.setrecursionlimit(12000)
    rng = Random(5621)
    for i in range(300):
        n = rng.randrange(130 if i < 290 else 6000)
        xs = list(range(n))
        rng.shuffle(xs)
        check(build(rng, xs, rng.randrange(1, 10)),
              [rng.randrange(1+n//4) for _ in xs], rng.randrange(1, 64))
    # Check the adjacent-pair answer without sorting every prefix in the reference.
    n = 5000
    t = staircase(n)
    for w in [range(n, 0, -1), range(n)]:
        solver = Descent(w)
        answer = solver.solve(t)
        assert answer == (set(range(0, n, 2)) if w[0] > w[1] else set(range(n//2, n)))
        print('staircase', solver.rounds, solver.comparisons)
    n = 50000
    tree = build(rng, list(range(n)), 19)
    rounds = check(tree, [rng.randrange(n) for _ in range(n)], 53)
    assert len(rounds[0]) >= 3
    print('branching', rounds)
