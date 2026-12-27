"""Random shifted grids, actual depth-scan merges and sorting on failure."""
from itertools import permutations, product
from random import Random
from check_depth_scan import scan


def check(cols, weights, b, offset, k):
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

    def greedy(a, d):
        base = set(range(a))
        out = set()
        for x in sorted(range(a, d), key=weights.__getitem__):
            if rank(base | {x}) > rank(base):
                base.add(x)
                out.add(x)
        return out

    optimum = greedy(0, n)
    slack = [rank(range(i)) - len(optimum.intersection(range(i))) for i in range(n+1)]
    failures = 0
    s = 1
    blocks = [(i, i+1, greedy(i, i+1)) for i in range(n)]
    while s < n:
        groups = [[]]
        for block in blocks:
            if s*b < n and block[0] and (block[0] - offset) % (b*s) == 0:
                groups.append([])
            groups[-1].append(block)
        blocks = []
        for group in groups:
            a, d = group[0][0], group[-1][1]
            assert d-a <= s*b
            order = []
            for l, r, winners in group:
                order.extend(sorted(winners))
                order.extend(sorted(set(range(l,r)) - winners))
            base = set(range(a))
            def local(I):
                return rank(base | {order[j] for j in I}) - rank(base)
            log, overflow = scan(d-a, local, lambda i: weights[order[i]], 2*k)
            if overflow:
                failures += 1
                assert any(slack[l] > k and (l-offset) % s == 0 for l, _, _ in group[1:])
                chosen = greedy(a, d)
            else:
                chosen = set(range(a,d)) - {order[x] for x in log if x is not None}
                assert chosen == greedy(a,d)
            blocks.append((a,d,chosen))
        s *= b
    assert blocks[0][2] == optimum
    return failures


if __name__ == '__main__':
    rng = Random(90)
    cases = [check(c, w, 2, rng.randrange(2), 0)
             for c in product(range(4), repeat=4) for w in permutations(range(4))]
    for j in range(1200):
        n = rng.randrange(5, 31)
        cases.append(check([rng.randrange(256) for _ in range(n)], rng.sample(range(n), n),
                           rng.randrange(2, 7), rng.randrange(100000), j%3))
    print(len(cases), 'instances,', sum(cases), 'fallbacks')
