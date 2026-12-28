"""Exact tests of one common graph over every mask. No numerical calibration."""
from collections import Counter
from math import prod
from random import Random
from check_batch_repair import scan, vamos
from check_circuit_birth import binary


def check(rank, n, rng):
    E = set(range(n))
    m = 1 << n
    sets = [{x for x in E if i >> x & 1} for i in range(m)]
    order = rng.sample(range(n), n)
    # Each priority is independently selected from two values.
    score = [(-rng.randrange(1, 6), rng.randrange(1, 6)) for _ in E]
    bases = [scan(rank, set(), sorted(order, key=lambda x: score[x][x in s]))
             for s in sets]
    p = Counter(x for b in bases for x in b)  # units 1/m
    graph = Counter()  # units 1/m^2
    for x in E:
        def h(mask):
            yes = Counter(i & ~mask for i, b in enumerate(bases) if x in b)
            return p[x]*m - (sum(t*t for t in yes.values()) << (n-mask.bit_count()))
        prev = mask = 0
        for y in rng.sample(sorted(E-{x}), n-1):
            mask |= 1 << y
            nxt = h(mask)
            assert nxt >= prev
            graph[x, y] = nxt-prev
            prev = nxt
    for x in E:
        degree = sum(t for pair, t in graph.items() if x in pair)
        assert degree <= 2*p[x]*(m-p[x])
    deficit = 0
    for s in sets:
        slack = rank(s)*m-sum(p[x] for x in s)
        for side in (s, E-s):
            cut = sum(t for (x,y), t in graph.items() if x in side and y not in side)
            assert cut <= slack*m
        deficit += (len(s)-rank(s))*prod(p[x] if x in s else m-p[x] for x in E)
    assert deficit <= sum(graph.values())*m**(n-2)
    return m


if __name__ == '__main__':
    rng = Random(31)
    count = 0
    for _ in range(100):
        cols = [rng.randrange(16) for _ in range(8)]
        count += check(binary(cols), 8, rng)
        count += check(vamos, 8, rng)
    print(count, 'cut checks passed')
