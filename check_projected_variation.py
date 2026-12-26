"""Rank-table checks of partial minimisation and independent messages on a path."""
from random import Random

rng = Random(365)
strict = 0


def matrix(n):
    cols = [rng.randrange(1 << rng.randint(2, n)) for _ in range(n)]
    r = []
    for x in range(1 << n):
        basis = {}
        for i, v in enumerate(cols):
            if not (x >> i & 1):
                continue
            while v and v.bit_length() in basis:
                v ^= basis[v.bit_length()]
            if v:
                basis[v.bit_length()] = v
        r.append(len(basis))
    return r


def cost(r, s):
    # Max number of new wins when replacing r by s, over all strict orders.
    dp = [0] * len(r)
    for x in range(1, len(r)):
        mask = x
        while mask:
            y = x ^ (mask & -mask)
            mask &= mask - 1
            diff = s[x] - s[y] - r[x] + r[y]
            dp[x] = max(dp[x], dp[y] + max(diff, 0))
    return dp[-1]


def union(r, s):
    # Full domain formulation. For rank functions an optimum has y subset x.
    return [min(r[y]+s[y]+(x & ~y).bit_count() for y in range(len(r)))
            for x in range(len(r))]


def channel(n):
    groups = [0]*rng.randint(1, min(3,n))
    for i in range(n):
        groups[rng.randrange(len(groups))] |= 1 << i
    # Arbitrary additive rewards. Empty masks and repeated states allowed.
    out = [(0,0)]
    for g in groups:
        p = rng.randint(0, g.bit_count())
        out += [(s | g, b + p) for s,b in out]
    return out


def split(r, a, states):
    b = len(r)-1-a
    return [min(r[x & a | s & b]+r[x & b | s & a]-p for s,p in states)
            for x in range(len(r))]


def path(r, a, b, left, right):
    mid = (len(r)-1) ^ a ^ b
    return [min(r[x & a | l & ~a]+r[x & mid | l & a | t & b]+r[x & b | t & ~b]-p-q
                for l,p in left for t,q in right) for x in range(len(r))]


for _ in range(500):
    n = rng.randint(4,8)
    r,s,t = [matrix(n) for _ in range(3)]
    f,g = union(r,t), union(s,t)
    for x,y,u,v in ((r,s,f,g),(s,r,g,f)):
        assert cost(u,v) <= cost(x,y)
        strict += cost(u,v) < cost(x,y)
    a = (1 << (n//3))-1
    b = a << (n-n//3)
    l,h = channel(n),channel(n)
    u,v = split(r,a,l),split(r,b,h)
    w = path(r,a,b,l,h)
    assert cost(u,w) <= cost(r,v)
    assert cost(w,u) <= cost(v,r)
    assert cost(v,w) <= cost(r,u)
    assert cost(w,v) <= cost(u,r)
    for x in range(1 << n):
        for i in range(n):
            assert w[x | 1 << i] - w[x] in (0,1)
print("500 unions and 500 two-edge paths, strict directed improvements:", strict)
