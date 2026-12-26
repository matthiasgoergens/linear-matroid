"""Exercise the mixed lift/quotient recursion. Greedy simulates the local solvers."""
from functools import lru_cache
from random import Random

rng = Random(87271)
counts = [0, 0, 0]


def binary(cols):
    @lru_cache(None)
    def rank(s):
        pivots = {}
        for i in s:
            v = cols[i]
            while v and v.bit_length() in pivots:
                v ^= pivots[v.bit_length()]
            if v:
                pivots[v.bit_length()] = v
        return len(pivots)
    return rank


def jobs(windows):
    @lru_cache(None)
    def rank(s):
        free = set(s)
        for a, b in sorted(windows, key=lambda j: j[1]):
            x = min((t for t in free if a <= t <= b), default=None)
            if x is not None:
                free.remove(x)
        return len(s) - len(free)
    return rank


def test(M, levels, n):
    E = frozenset(range(n))
    order = rng.sample(range(n), n)

    def solve(C, A, d):
        def greedy(rank):
            chosen = frozenset()
            for x in order:
                if x in A and rank(C | chosen | {x}) > rank(C | chosen):
                    chosen |= {x}
            return chosen
        G = greedy(M)
        if d == len(levels) or not A:
            return G
        Q, lift = levels[d]
        counts[lift] += 1
        F = greedy(Q)
        assert (G <= F if lift else F <= G)
        k = len(G ^ F)
        assert k <= abs(M(E) - Q(E))
        if not k:
            return F
        U = F if lift else A - F
        base = C if lift else C | F

        def rank(J):
            if lift:
                return len(J) + M(base | (U - J)) - M(base | U)
            return M(base | J) - M(base)

        def recurse(J):
            if lift:
                return J - solve(base | (U - J), J, d+1)
            return solve(base, J, d+1)

        S = frozenset(x for x in U if rng.randrange(2 << ((d+1)//2)) == 0)
        B = recurse(S)
        V = frozenset()
        earlier = frozenset()
        for x in reversed(order) if lift else order:
            if x in U and rank(earlier | {x}) > rank(earlier):
                V |= {x}
            if x in B:
                earlier |= {x}
        assert V & S == B
        R = recurse(V)
        assert G == F ^ R
        counts[2] += 1
        return F ^ R
    solve(frozenset(), E, 0)


for _ in range(1000):
    n = rng.randrange(4, 25)
    r = rng.randrange(1, n)
    cols = [rng.randrange(1 << r) for _ in range(n)]
    M = binary(cols)
    levels = []
    for d in range(4):
        lift = rng.randrange(2)
        b = 1 << d
        if lift:
            Q = binary([x << (r * (i//b)) for i, x in enumerate(cols)])
        else:
            Q = binary([x % (1 << (r*(d+1)//5)) for x in cols])
        levels.append((Q, lift))
    test(M, levels, n)
    windows = [(rng.randrange(i+1), rng.randrange(i, n))
               for i in rng.sample(range(n), r)]
    test(jobs(windows), [(jobs([(a,b) for a,b in windows if a//s == b//s]), 0)
                         for s in (1,2,4,8)], n)
print("2000 instances, quotient and lift calls, filters:", counts)
