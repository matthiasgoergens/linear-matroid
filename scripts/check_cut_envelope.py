"""One synthetic cut model, tested across orders, exceptions and releases."""
from itertools import permutations
from functools import lru_cache
from random import Random
from check_release_context import subsets, greedy, scan, vamos


def check(rank, B, blocks, shadow, orders):
    E = frozenset(shadow)
    X = E-B
    sets = list(subsets(E))
    unions = [frozenset().union(*bs) for bs in subsets(blocks)]

    def solve(order):
        @lru_cache(None)
        def opt(c, a, dual=False):
            def rev(z):
                return len(z)+rank(E-z)-len(B)
            return frozenset(scan(rev if dual else rank, c,
                                  [v for v in (order[::-1] if dual else order) if v in a]))
        return opt

    synth = solve(shadow)

    def model(R):
        T = E-R
        F = (B-R) | synth(B-R, (B & R) | (X-R))
        cost = 3*len(F-B) + len(synth(B-T, (B & T) | (X-T))-B)
        parts = []
        for I in blocks:
            dual = I <= R
            rows, basis, side = (X, E-F, R) if dual else (B, F, T)
            ext = side-rows-basis-I
            cost += len(ext & synth(basis-(I & rows), (I & rows) | ext, dual))
            parts.append((I, rows, basis, dual))
        return cost, parts, len(F-B)

    models = list(map(model, unions))
    budget, parts, _ = min(models, key=lambda t: t[0])
    assert budget*len(models) <= 8*sum(m[2] for m in models)
    req = [(r, x) for I in blocks for r in I & B for x in X-I
           if shadow.index(r) < shadow.index(x)]
    for order in orders:
        opt = solve(order)
        bad = [(r, x) for r, x in req if order.index(x) < order.index(r)]
        cover = min(len(A) for A in sets if all(r in A or x in A for r, x in bad))
        for S in sets:
            pred = set()
            for I, rows, basis, dual in parts:
                free = I & S
                w = opt(basis-(free & rows), free-(basis-rows), dual)
                pred.update(free-w if dual else w)
            assert len(pred) == len(B & S)
            assert len(pred-opt(B-S, S)) <= budget+cover


if __name__ == '__main__':
    rng = Random(2027)
    for i in range(40):
        n = 5 if i < 30 else 8
        if n == 5:
            cols = [1, 2]+[rng.randrange(4) for _ in range(3)]
            table = {a: len(greedy(cols, (), a)) for a in subsets(range(n))}
            rank = table.__getitem__
            orders = permutations(range(n))
        else:
            rank = vamos
            orders = [rng.sample(range(n), n) for _ in range(32)]
        B = frozenset(scan(rank, frozenset(), rng.sample(range(n), n)))
        groups = rng.sample(range(n), n)
        blocks = [frozenset(groups[j::3]) for j in range(3)]
        check(rank, B, blocks, rng.sample(range(n), n), orders)
    print('3600 binary and 320 Vamos order tests, all releases')
