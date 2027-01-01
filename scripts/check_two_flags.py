"""Check every subset and every prefix union on small two-flag instances."""
from itertools import combinations, permutations
from random import Random
from check_chain_rivals import rank


def flags(n, r, rng, reverse=False):
    E = set(range(n))
    p = rng.sample(sorted(E), n)
    q = p[::-1] if reverse else rng.sample(p, n)
    A = [set(p[:i]) for i in range(n+1)]
    B = [set(q[:j]) for j in range(n+1)]
    table = [[r(a | b) for b in B] for a in A]
    dots = {(i,j) for i in range(1,n+1) for j in range(1,n+1)
            if table[i][j-1]+table[i-1][j] > table[i-1][j-1]+table[i][j]}
    assert len(dots) == r(E)
    edges = {(x,(i,j)) for x in E for i,j in dots if x not in A[i-1] | B[j-1]}
    for size in range(n+1):
        for u in combinations(E, size):
            assert len({z for x,z in edges if x in u}) >= r(set(u))
    for a in A:
        for b in B:
            assert len({z for x,z in edges if x in a|b}) == r(a|b)
    # All sequences of winners obtained by taking a front modulo span.
    # Earlier dependent items cannot change the flat.
    def walk(S, winners):
        flat = {x for x in E if r(S|{x}) == len(S)}
        if flat == E:
            pos = {x:i for i,x in enumerate(winners + sorted(E-S))}
            assert {min(p[i-1], q[j-1], key=pos.get) for i,j in dots} == S
            return
        for x in {next(x for x in order if x not in flat) for order in (p,q)}:
            assert any(x in (a,b) and a not in flat and b not in flat
                       for i,j in dots for a,b in [(p[i-1],q[j-1])])
            walk(S|{x}, winners+[x])
    walk(set(), [])
    if reverse:
        assert all(i+j <= n+1 for i,j in dots)


def test_cube(n, r, rng):
    X, Y = set(range(n//2)), set(range(n//2,n))
    if r(X) != r(Y) or r(X) != n//2:
        return
    k = rng.randrange(2, 6)
    u = [[rng.randrange(10) for _ in range(n)] for _ in range(k)]
    def price(x,y):
        return sum(abs(row[x]-row[y]) for row in u)
    w = min(sum(price(x,y) for x,y in enumerate(p)) for p in permutations(Y))
    s = sum(2*r(z)-len(z) for row in u for i in range(1,10)
            for z in [{x for x in X|Y if row[x]>=i}])
    assert w*w <= k*(k+1)**2*s*s
    if k == 2:
        assert w <= s


if __name__ == '__main__':
    rng = Random(6743)
    exceptional = {frozenset((2*i,2*i+1,2*j,2*j+1))
                   for i,j in combinations(range(4),2) if (i,j)!=(2,3)}
    def vamos(s):
        return 3 if frozenset(s) in exceptional else min(len(s),4)
    for t in range(600):
        n = 8
        a = [1,2,4,8]*2
        for _ in range(25):
            i,j = rng.sample(range(4,8),2)
            a[i] ^= a[j]
        def binary(s):
            return rank(a[i] for i in s)
        r = vamos if t % 3 == 0 else binary
        flags(n,r,rng,t % 5 == 0)
        if r is binary:
            test_cube(n,r,rng)
    print('600 flag tables (including 200 Vamos), 400 weighted transports passed')
