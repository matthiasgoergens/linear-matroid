"""Exhaust the swap-to-next rule on K4 with a cyclic proposal."""
from itertools import permutations
from functools import lru_cache

edges = ((0,1),(1,2),(2,3),(3,0),(0,2),(3,1))
orders = tuple(permutations(range(4)))
m = len(edges)
D = 4


def bit(order, e):
    x, y = edges[e]
    return int(order.index(x) > order.index(y))


@lru_cache(None)
def masses(sample):
    k = len(sample)
    answers = {tuple(bit(order, e) for e in sample) for order in orders}
    weights = {a: 4**(k-sum(a)) for a in answers}
    assert sum(weights.values()) <= 4**(4+k)
    return weights


@lru_cache(None)
def predict(sample, prefix):
    j = len(prefix)
    w = masses(sample)
    u, v = (sum(t for a,t in w.items() if a[:j+1] == prefix+(z,)) for z in (0,1))
    return int(u+v <= D*v)


def check(order, k):
    bits = tuple(bit(order, e) for e in range(m))
    online = [[0,0] for _ in range(k)]
    screen = [[0,0] for _ in range(k)]
    for perm in permutations(range(m)):
        sample = perm[:k]
        truth = tuple(bits[e] for e in sample)
        f = r = 0
        for j in range(k):
            prefix = truth[:j]
            if predict(sample, prefix) != truth[j]:
                online[j][truth[j]] += 1
                r += truth[j]
                f += 1-truth[j]
            for i in range(j,m):
                p = list(perm)
                p[i], p[j] = p[j], p[i]
                actual = bits[p[j]]
                if predict(tuple(p[:k]), prefix) != actual:
                    screen[j][actual] += 1
        a = sum(masses(sample).values())
        c = masses(sample)[truth]
        assert D**r*c <= a and D**f*c <= (D-1)**f*a
    for j in range(k):
        assert screen[j] == [(m-j)*z for z in online[j]]


def pivot(active, sample):
    kept = set()
    unique = 0
    for x in range(4):
        blockers = sum(1 for i, (u, v) in enumerate(edges)
                       if sample & (1 << i) and
                       ((x == u and v in kept) or (x == v and u in kept)))
        if not blockers:
            kept.add(x)
        unique += blockers == 1
    leftover = sum(1 for i, (u, v) in enumerate(edges)
                   if active & (1 << i) and u in kept and v in kept)
    return leftover, unique


def thinning():
    # Relabelling handles all vertex orders by varying the active graph.
    for active in range(1 << m):
        for q in (1, 2, 3, 7):
            diff = 0
            for s in range(1 << m):
                if not s & ~active:
                    left, unique = pivot(active, s)
                    weight = (q-1)**(active ^ s).bit_count()
                    diff += weight * (left - (q-1)*unique)
            assert diff == 0


if __name__ == "__main__":
    thinning()
    for order in orders:
        for k in range(1,m+1):
            check(order,k)
    print("24 orders x 6 sample sizes x 720 permutations passed")
