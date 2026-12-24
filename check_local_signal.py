"""Integer checks. Probabilities have common denominator len(orders)."""
from itertools import combinations, permutations
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy


def subsets(a):
    return [frozenset(s) for k in range(len(a)+1) for s in combinations(a, k)]


def check(n, rank, orders):
    e = frozenset(range(n))
    r = {x: rank(x) for x in subsets(e)}
    samples = [(scan(r.__getitem__, frozenset(), o), o) for o in orders]
    m = len(samples)
    p = [sum(x in g for g, _ in samples) for x in e]
    count = 0
    for a in subsets(e):
        if not a:
            continue
        sub = subsets(a)
        mass = {s: sum(p[x] for x in s) for s in sub}
        gaps = 0
        dual_gaps = 0
        signals = {y: 0 for y in a}
        for g, order in samples:
            f = frozenset(g - a)
            local = {s: r[f | s] - len(f) for s in sub}
            gaps += max(mass[s] - m * local[s] for s in sub)
            d = (e - g) - a

            def dual(s):
                return len(s) + r[e - s] - r[e]

            dual_gaps += max(m * (len(s)-dual(d | s)+dual(d))-mass[s] for s in sub)
            l = frozenset()
            for x in order:
                if x in a:
                    assert len(l & g) == local[l]
                    signals[x] += m * len(l & g) - mass[l]
                    l = l | {x}
        assert gaps == dual_gaps
        for y in a:
            assert signals[y] + gaps >= p[y] * (m-p[y])
            count += 1
    return count


if __name__ == '__main__':
    rng = Random(179)
    orders = list(permutations(range(5)))
    total = 0
    for mask in range(64):
        cols = [1, 2, 4, mask & 7, mask >> 3]
        rank = lambda s: len(greedy(cols, (), s))
        total += check(5, rank, orders)
        total += check(5, rank, rng.choices(orders, k=21))
    print(total, 'binary neighbourhood and pivot tests')
    print(check(8, vamos, [rng.sample(range(8), 8) for _ in range(60)]),
          'Vamos tests')
