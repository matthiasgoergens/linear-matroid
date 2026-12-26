"""Exhaust one descent step, using explicit graphs and exact scan laws."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product

N = 4
D = 4
vertices = range(N)
possible = [(i, j) for i in range(2) for j in range(2, N)]


@lru_cache(None)
def outcomes(edges):
    counts = Counter()
    for order in permutations(vertices):
        victims = set()
        kept = set()
        for v in order:
            if any((min(u, v), max(u, v)) in edges for u in kept):
                victims.add(v)
            else:
                kept.add(v)
        counts[frozenset(victims)] += 1
    return counts


def step(edges, a, width, paid=(0,) * N, multiplicity=1):
    if width == 0:
        y = [min(D, x + p) for x, p in zip(a, paid)]
        assert all(y[i] + y[j] >= D for i, j in edges)
        best = N
        for t in range(1, D + 1):
            cover = [v for v in vertices if (y[v] >= t if v < 2 else y[v] > D-t)]
            assert all(i in cover or j in cover for i, j in edges)
            best = min(best, len(cover))
        assert D * best <= sum(y)
        nxt = [min(D, x+3) if p else max(0, x-1) for x, p in zip(a, paid)]
        yield multiplicity, nxt, sum(y), sum(map(bool, paid))
        return
    band = tuple((i, j) for i, j in edges if not paid[i] and not paid[j]
                 and width < 2*(D-a[i]-a[j]) <= 2*width)
    for victims, k in outcomes(band).items():
        new = tuple(width if i in victims else paid[i] for i in vertices)
        yield from step(edges, a, width//2, new, multiplicity*k)


def potential(a, b):
    return sum((x-D*z)**2+x for x, z in zip(a, b))


def check():
    cases = 0
    for mask in product(range(2), repeat=len(possible)):
        edges = tuple(e for e, on in zip(possible, mask) if on)
        b = min((b for b in product(range(2), repeat=N)
                 if all(b[i]+b[j] for i, j in edges)), key=sum)
        for a in product(range(D+1), repeat=N):
            lhs = victims = mass = 0
            for k, nxt, cost, count in step(edges, a, D):
                lhs += k*(potential(nxt, b)+2*cost-12*count)
                victims += k*count
                mass += k
            assert mass == 24**3
            assert victims <= mass*2*sum(b)
            assert lhs <= mass*(potential(a, b)+2*D*sum(b))
            cases += 1
    print(cases, "graph/state pairs passed")


if __name__ == "__main__":
    check()
