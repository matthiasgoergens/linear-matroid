"""Check the two-ideal separation using binary columns as bit masks."""


def rank(items):
    pivots = {}
    for v in items:
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
    return len(pivots)


def greedy(order, seed=()):
    result = []
    for x in order:
        prefix = list(seed) + result
        if rank(prefix + [x]) > rank(prefix):
            result.append(x)
    return set(result)


def mixed(basis):
    return [sum(basis) ^ x for x in basis]


def check(m, k):
    G = [1 << i for i in range(2*m+k)]
    a, b, t = G[:m], G[m:2*m], G[2*m:]
    c, d, x = map(mixed, [a, b, t])
    f = sum(G)
    p = c + d + a + b + x + t + [f]
    q = G + c + d + x + [f]
    assert len(set(p)) == len(p) and set(p) == set(q)
    for order in (p, q):
        assert max(map(order.index, a)) < min(map(order.index, x))
        assert max(map(order.index, b)) < min(map(order.index, t))
        assert order[-1] == f
    H = greedy(p)
    assert H == set(c+d+x) and greedy(q) == set(G)
    for s, y in [(a, c), (b, d), (t, x)]:
        for i, u in enumerate(s):
            v = y[(i+1) % len(y)]
            assert rank((set(G)-{u}) | {v}) == len(G)
            assert p.index(v) < p.index(u)
    left, right = a+x, b+t
    assert rank(left) == rank(right) == m+k
    assert rank(left+t) == rank(right+t) == m+k
    assert rank(a+b+t+x) == 2*m+k
    assert H - greedy(p, left) == set(c+x)
    assert H - greedy(p, right) == set(d+x)
    # Every ideal spanning T contains a whole bank A or B. Without
    # either it cannot use even one of X,T or the final column.
    assert rank(c+d+a+b) + k == rank(c+d+a+b+t)
    print(f'm={m}, k={k}, sizes {2*m+k}, {m+k}, {k}')


for dims in [(4, 4), (16, 4), (32, 6), (64, 4)]:
    check(*dims)
