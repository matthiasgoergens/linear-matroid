"""Enumerate every release after each fair cut, including binary residuals."""
from functools import lru_cache
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy


def subsets(items):
    for i in range(1 << len(items)):
        yield frozenset(x for j,x in enumerate(items) if i >> j & 1)


def check(rank, order, b, blocks, cols=None):
    e = frozenset(order)
    x = e-b

    @lru_cache(None)
    def opt(c, a):
        return scan(rank,c,[v for v in order if v in a])

    @lru_cache(None)
    def rev(c, a):
        def dual(z):
            return len(z)+rank(e-z)-len(b)
        return scan(dual,c,[v for v in reversed(order) if v in a])

    def face(s):
        return opt(b-s,s)

    def cut(r):
        return (b-r) | face((b&r)|(x-r))

    costs = {r:len(cut(r)-b) for r in
             (frozenset().union(*bs) for bs in subsets(blocks))}
    assert len(costs)*max(costs.values()) <= 4*sum(costs.values())
    bills = worst = 0
    releases = list(subsets(order))
    for r,k in costs.items():
        t, f = e-r, cut(r)
        other = costs[t]
        parts = []
        leak = 0
        for a in blocks:
            if a <= t:
                rows, basis, side, solve = b, f, t, opt
            else:
                rows, basis, side, solve = x, e-f, r, rev
            cross = side-rows-basis-a
            leak += len(solve(basis-(a&rows),(rows&a)|cross)&cross)
            parts.append((a, rows, basis, solve))

        def predict(s):
            p = set()
            for a,rows,basis,solve in parts:
                free = a&s
                local = solve((basis-(a&rows))|((a&rows)-s),free-(basis-rows))
                p.update(local if a <= t else free-local)
            assert len(p) == len(b&s)
            return p

        bill = 3*k+other+leak
        err = max(len(predict(s)-face(s)) for s in releases)
        assert max(costs.values()) <= err <= bill
        worst += err
        bills += bill
        if cols is not None:
            # Recover the binary block matrix by single exchanges at f.
            d = [1 << i for i in range(len(b))]+[0]*len(x)
            for a in blocks:
                for i in a&b&f:
                    for j in (a&x)-f:
                        if len(greedy(cols,f-{i},[j])):
                            d[j] |= 1 << i
            diff = [cols[i] if i in b else cols[i]^d[i] for i in range(len(e))]
            mu = len(greedy(diff,(),order)-b)
            assert err <= mu <= bill
            for s in releases:
                assert greedy(d,b-s,[v for v in order if v in s]) == predict(s)
    assert worst <= bills <= 8*sum(costs.values())
    return len(costs)*len(releases)


if __name__ == '__main__':
    rng = Random(125)
    count = 0
    for i in range(120):
        n = 8 if i%3 == 0 else rng.randrange(3,9)
        order = rng.sample(range(n),n)
        cols = None
        if i%3:
            k = rng.randrange(1,n)
            cols = [1<<j for j in range(k)]+[rng.getrandbits(k) for _ in range(n-k)]
            rank = lambda s: len(greedy(cols,(),s))
            b = frozenset(range(k))
        else:
            rank = vamos
            b = frozenset(scan(rank,set(),rng.sample(order,n)))
        blocks = [frozenset([j]) for j in order]
        size = rng.randint(1,min(5,n))
        while len(blocks)>size:
            a = blocks.pop(rng.randrange(len(blocks)))
            j = rng.randrange(len(blocks))
            blocks[j] |= a
        count += check(rank,order,b,blocks,cols)
    print(count, "cut/release combinations on 120 binary and Vamos examples")
