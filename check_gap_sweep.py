"""Adaptive gap sweep. Direct scans stand in for the anchor batch oracle."""
from itertools import permutations
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_exchange_boundary import subsets


def sweep(layout, B, rank, price, rng):
    E = frozenset(layout)
    n = len(layout)
    prefix = [frozenset(layout[:i]) for i in range(n+1)]

    def anchor(i):
        A = prefix[i]
        frozen = B-A
        free = E - (A ^ B)
        return (A-B) | scan(rank, frozen, sorted(free, key=price))

    if n < 2:
        return prefix
    S = frozenset(x for x in layout if rng.randrange(2))
    frozen = B-S
    sample = sweep([x for x in layout if x in S], B & S,
                   lambda A: rank(A | frozen)-rank(frozen), price, rng)
    s = [len(sample[len(A & S)]-A) for A in prefix]
    gaps = [0]
    while gaps[-1] < n:
        i = gaps[-1]
        gaps.append(min(n,i+1+s[i]))
        assert gaps[-1] <= n
    assert sum((1+s[i])**2 for i in gaps[:-1]) <= 2*(n+1+sum(s))
    known = {i: anchor(i) for i in gaps}
    out = [frozenset()]
    for l, r in zip(gaps, gaps[1:]):
        assert known[l] <= known[r] and len(known[r]-known[l]) == r-l
        pool = sorted(known[r]-known[l], key=price)
        for i in range(l+1, r):
            A = prefix[i]
            free = E - (A ^ B)
            fixed = (B-A) | (known[l] & free)
            out.append((A-B) | (known[l] & free) |
                       scan(rank, fixed, [x for x in pool if x in free]))
        out.append(known[r])
    assert out == [anchor(i) for i in range(n+1)]
    assert all(s[i] <= len(G-prefix[i]) for i, G in enumerate(out))
    assert sum(len(G-A) for G, A in zip(out, prefix))*2 == sum(
        abs(layout.index(next(iter(out[i+1]-out[i])))-i) for i in range(n))
    return out


if __name__ == '__main__':
    rng = Random(2081)
    for mask in range(64):
        columns = [1, 2, 4, mask & 7, mask >> 3]
        table = {a: len(greedy(columns, (), a)) for a in subsets(range(5))}
        for order in permutations(range(5)):
            sweep(rng.sample(range(5), 5), frozenset(range(3)), table.__getitem__,
                  order.index, rng)
    for _ in range(400):
        B = frozenset(scan(vamos, frozenset(), rng.sample(range(8), 8)))
        sweep(rng.sample(range(8), 8), B, vamos, rng.sample(range(8), 8).index, rng)
    print('7680 binary and 400 Vamos sweeps including recursive checks')
