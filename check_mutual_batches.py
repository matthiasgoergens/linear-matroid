"""Check batch reciprocity in both directions, including weighted counts."""
from itertools import combinations
from random import Random
from check_boundary import greedy


def subsets(s):
    for i in range(len(s)+1):
        yield from combinations(s, i)


def check(cols, order, c, d):
    n = len(cols)
    E = set(range(n))
    B = greedy(cols, (), range(n))
    X = E-B
    opt = {}
    for s in subsets(E):
        S = frozenset(s)
        opt[S] = (B-S) | greedy(cols, B-S, (x for x in order if x in S))
    bottoms, tops = set(), set()
    low = [0]*(n+1)
    high = [0]*(n+1)
    for S, F in opt.items():
        mass = c**len(B-S)*d**len(X-S)
        mutual = [(b, x) for b in B-F for x in F-B if opt[S-{b}] == opt[S-{x}]]
        for pairs in subsets(mutual):
            U = {b for b, x in pairs}
            V = {x for b, x in pairs}
            assert opt[S-U] == opt[S-V] == opt[S-U-V] == (F-V) | U
            tops.add((S, frozenset(pairs)))
            high[len(pairs)] += mass
        R = {y for y in E-S if opt[S | {y}] == F}
        edges = {(b, x) for b in B & R for x in X & R if order.index(x) < order.index(b)
                 and greedy(cols, F-{b}, [x])}
        for U in subsets(B & R):
            for V in combinations(X & R, len(U)):
                rows = {(b, min((x for x in V if (b, x) in edges), key=order.index, default=None))
                        for b in U}
                columns = {(max((b for b in U if (b, x) in edges), key=order.index, default=None), x)
                           for x in V}
                if rows == columns:
                    T = S.union(U, V)
                    bottoms.add((T, frozenset(rows)))
                    low[len(U)] += mass
    assert tops == bottoms
    assert all(l == h*(c*d)**i for i, (l, h) in enumerate(zip(low, high)))
    return len(opt), sum(len(p) >= 2 for s, p in tops)


if __name__ == '__main__':
    rng = Random(233)
    samples = batches = 0
    for n in range(2, 11):
        for _ in range(60):
            cols = [rng.randrange(1 << (n//2)) for _ in range(n)]
            a, b = check(cols, rng.sample(range(n), n), rng.randrange(1, 8), rng.randrange(8))
            samples += a
            batches += b
    print(samples, 'samples and', batches, 'batches of size at least two')
