"""Check the public assignment and optimum weighted cover by enumeration."""
from itertools import product
from random import Random


def assignments(pairs):
    for p in product(*[[None]+sorted(x & z) for x, z in pairs]):
        chosen = [y for y in p if y is not None]
        if len(chosen) == len(set(chosen)):
            yield {i: y for i, y in enumerate(p) if y is not None}


def check(pairs):
    m = len(pairs)
    keys = set(range(m))
    subsets = [{i for i in keys if mask >> i & 1} for mask in range(1 << m)]
    p = max(assignments(pairs), key=len)
    benchmarks = []
    best = {1: 4*m, 2: 4*m}
    for A, K in product(subsets, repeat=2):
        d = len(A)+len(K)
        h = len({max(x-A) for x, z in pairs
                 if x-A and z-K and max(x-A) == min(z-K)})
        assert h <= len(p)
        bad = {i for i, y in p.items()
               if any(x > y for x in pairs[i][0]-A)
               or any(z < y for z in pairs[i][1]-K)}
        assert len(bad) <= m-h+d
        kept = {i: y for i, y in p.items() if i not in bad and y not in A | K}
        assert all(max(pairs[i][0]-A) == y == min(pairs[i][1]-K)
                   for i, y in kept.items())
        assert len(kept)-d >= len(p)-len(bad)-2*d
        for w in best:
            best[w] = min(best[w], len(bad)+w*d)
        benchmarks.append((h, d))
    for h, d in benchmarks:
        for w in best:
            assert best[w] <= m-h+(w+1)*d
    return len(benchmarks)


if __name__ == '__main__':
    rng = Random(84)
    small = [set(), {0}, {1}, {0, 1}]
    total = sum(check(pairs) for pairs in product(list(product(small, repeat=2)), repeat=2))
    for _ in range(100):
        total += check([({i} | {j for j in range(5) if rng.randrange(3) == 0},
                         {i} | {j for j in range(5) if rng.randrange(3) == 0})
                        for i in range(5)])
    print(total, 'deletion benchmarks')
