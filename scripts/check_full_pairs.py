"""Exhaust the capped matching identity in FULL_PAIRS.md on small integer costs."""
from itertools import combinations, permutations, product


def check(sizes):
    d = sum(sizes)
    part = [i for i, size in enumerate(sizes) for _ in range(size)]
    edges = [(i, j) for i in range(d) for j in range(d) if part[i] == part[j]]
    perfect = [tuple(edges.index((i, j)) for i, j in enumerate(p))
               for p in permutations(range(d)) if all(part[i] == part[j] for i, j in enumerate(p))]
    partial = [set(z for p in perfect for z in combinations(p, k)) for k in range(d+1)]
    for costs in product(range(3), repeat=len(edges)):
        f = [min(sum(costs[i] for i in z) for z in layer) for layer in partial]
        for m in range(1, d+1):
            t = f[m]-f[m-1]
            assert 0 <= t <= 2
            w = min(sum(min(t, costs[i]) for i in z) for z in perfect)
            assert w == f[m]+(d-m)*t
    print(sizes, 3**len(edges), 'cost matrices, all matching sizes verified')


if __name__ == '__main__':
    for parts in [(1,), (2,), (3,), (1, 2), (2, 2)]:
        check(parts)
