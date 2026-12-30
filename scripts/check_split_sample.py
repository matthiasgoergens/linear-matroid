"""Every split and pilot on seeded binary and Vámos orders, plus the face duel."""
from itertools import combinations
from random import Random
from check_batch_repair import vamos
from check_boundary import greedy


def subsets(s):
    for i in range(len(s)+1):
        for t in combinations(s, i):
            yield frozenset(t)


def check(n, rank, rng):
    E = frozenset(range(n))
    r = {s: rank(set(s)) for s in subsets(E)}
    order = rng.sample(range(n), n)

    def solve(C, U):
        W = C
        for x in order:
            if x in U and r[W | {x}] > r[W]:
                W = W | {x}
        return W-C

    emp = frozenset()
    G = solve(emp,E)
    cases = 0
    for X in subsets(E):
        A = solve(emp,X)
        B = solve(X,E)
        d = len(A-G)
        assert d == len((G-X)-B) == r[X]-len(X & G)
        for T in subsets(E-X):
            U = X | T
            F = solve(emp,U)
            D = solve(X,U)
            assert len(A-F) == len((F-X)-D) <= d
            for y in (G-X)-B:
                circuit = {y} | {a for a in B if r[X | (B-{a}) | {y}] == r[E]}
                if circuit <= T:
                    assert y in (F-X)-D
            for S in subsets(X):
                C = X-S
                P = solve(C,U)
                H = solve(C,X)
                assert len(H-P) == len((P-X)-D) <= len(A-F)
                for x in A-F:
                    co = {x} | {a for a in X-A if r[(A-{x}) | {a}] == r[X]}
                    if co <= S:
                        assert x in H-P
                cases += 1
    return cases


def duel(m):
    # basis vectors 0..m, plus their sum and the sum with coordinate i removed
    e = list(range(m+1))
    u = (1 << (m+1))-1
    cols = [1 << i for i in e]+[u]+[u ^ (1 << i) for i in e[1:]]
    B = set(e)
    a = m+1
    order = e[1:]+[0,a]+list(range(a+1,2*a))
    assert set(greedy(cols, (), order)) == B
    for i in e[1:]:
        changed = [a+i]+[x for x in order if x not in (a+i,i)]+[i]
        assert set(greedy(cols, (), changed)) == (B-{0,i}) | {a,a+i}
    return m


if __name__ == '__main__':
    rng = Random(138)
    trials = check(8,vamos,rng)
    for _ in range(16):
        cols = [rng.randrange(8) for _ in range(6)]
        trials += check(6,lambda s: len(greedy(cols, (), s)),rng)
    print(trials, 'split/pilot combinations,', sum(duel(i) for i in range(1,32)), 'duels')
