"""Longest low-depth prefixes versus all segmentations on binary matroids."""
from itertools import permutations, product
from random import Random
from functools import lru_cache
from check_depth_scan import scan


def check(cols, weights, k):
    n = len(cols)

    def rank(labels):
        pivots = {}
        for j in labels:
            x = cols[j]
            while x and x.bit_length() in pivots:
                x ^= pivots[x.bit_length()]
            if x:
                pivots[x.bit_length()] = x
        return len(pivots)

    @lru_cache(None)
    def truth(a, d):
        base = set(range(a))
        out = set()
        for x in sorted(range(a,d), key=weights.__getitem__):
            if rank(base | {x}) > rank(base):
                base.add(x)
                out.add(x)
        curve = [rank(range(i)) - rank(range(a)) - len(out.intersection(range(a,i)))
                 for i in range(a,d+1)]
        return out, curve

    # Simulation, using the naive maxima implementation in check_depth_scan.
    a = work = 0
    blocks = []
    while a < n:
        w = 1
        r = rank(range(a))
        def minor(I):
            return rank(list(range(a)) + [a+j for j in I]) - r
        while True:
            m = min(w, n-a)
            work += m
            log, overflow = scan(m, minor, lambda i: weights[a+i], k)
            if overflow or m == n-a:
                break
            w *= 2
        if overflow:
            log.pop()
        d = a + len(log)
        assert d > a
        winners = set(range(a, d)) - {a+j for j in log if j is not None}
        blocks.append((a,d,winners))
        a = d

    # Independent checks, including the optimum number of pieces.
    assert work <= 4*n
    dp = [0]
    for d in range(1,n+1):
        dp.append(1+min(dp[a] for a in range(d) if max(truth(a,d)[1]) <= k))
    assert dp[-1] == len(blocks)
    G, curve = truth(0,n)
    H = set()
    local = []
    for a,d,winners in blocks:
        out, values = truth(a,d)
        assert out == winners and max(values) <= k
        H.update(winners)
        local += values[:-1]
    R = sum(curve) - sum(local)
    assert all(curve[i] - v == len(H.intersection(range(i))) - len(G.intersection(range(i)))
               for i,v in enumerate(local))
    assert R == sum(G) - sum(H), (cols,weights,k,G,H,curve,local,blocks)
    assert len(G-H)**2 <= (len(blocks)-1)*R
    return len(blocks)


if __name__ == '__main__':
    rng = Random(9087)
    cases = [check(c,w,k) for c in product(range(4),repeat=4)
             for w in permutations(range(4)) for k in range(2)]
    for i in range(600):
        n = rng.randrange(5,18)
        cases.append(check([rng.randrange(64) for _ in range(n)],rng.sample(range(n),n),i%4))
    print(len(cases), 'cases,', sum(c>1 for c in cases), 'with multiple pieces')
