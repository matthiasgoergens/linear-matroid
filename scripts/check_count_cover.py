"""Check exact ambiguity via nested contexts, and the one-heavy-key cover."""
from itertools import combinations, permutations
from random import Random


def subsets(xs):
    return [frozenset(s) for k in range(len(xs)+1) for s in combinations(xs,k)]


def profile(f, order):
    a = frozenset()
    wins = [0]*len(order)
    for i in order:
        wins[i] = f[a|{i}]-f[a]
        a = a | {i}
    return tuple(wins)


def check(xs, precedence, f, g):
    ideals = [s for s in subsets(xs) if all(y not in s or x in s for x,y in precedence)]
    orders = [p for p in permutations(xs) if all(p.index(x)<p.index(y) for x,y in precedence)]
    fibers = {}
    for p in orders:
        fibers.setdefault(profile(g,p), []).append(profile(f,p))
    results = []
    for x in xs:
        ctx = [s for s in ideals if x not in s and s|{x} in ideals]
        def inc(t, s):
            return t[s|{x}]-t[s]
        radius = max(inc(f,a)-inc(f,b) for a in ctx for b in ctx
                     if a <= b and inc(g,a) == inc(g,b))
        assert radius == max(max(vals)-min(vals) for group in fibers.values()
                             for vals in [[v[x] for v in group]])
        results.append(radius)
    return sum(results)


def coverage(xs, rng):
    sets = [frozenset(x for x in xs if rng.randrange(2)) for _ in range(12)]
    return {s: sum(bool(s & a) for a in sets) for s in subsets(xs)}


def main():
    rng = Random(181)
    xs = range(6)
    for _ in range(100):
        precedence = [(x,y) for x,y in combinations(xs,2) if not rng.randrange(5)]
        h = coverage(xs,rng)
        g = coverage(xs,rng)
        check(xs,precedence,h,g)
        assert check(xs,precedence,{s: 10*h[s]+17*g[s] for s in h},
                     {s: h[s]+g[s] for s in h}) == 0
        leaves = {s: h[s-{0}] for s in h}
        target = {s: leaves[frozenset(xs)] if 0 in s else leaves[s] for s in h}
        helper = {s: leaves[s]+sum(bool(s & {0,i}) for i in xs[1:]) for s in h}
        assert check(xs,[],target,helper) == 0
    print('300 comparisons of nested bounds against full greedy output classes passed')


if __name__ == '__main__':
    main()
