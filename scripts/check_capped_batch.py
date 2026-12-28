"""Shared thinning and sparse interpolation, with direct scans for batch repair."""
from itertools import permutations
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_exchange_boundary import subsets


def capped(keys, requests, price, rng):
    # Each problem contracts frozen rows, then uses a subset of the common keys.
    if not keys:
        return [frozenset() for _ in requests]
    sample = frozenset(x for x in keys if rng.randrange(2))
    smaller = [(rank, frozen | (B-sample), live & sample, B & sample, cap)
               for rank, frozen, live, B, cap in requests]
    child = capped(sample, smaller, price, rng)
    out = []
    for answer, (rank, frozen, live, B, cap) in zip(child, requests):
        G = scan(rank, frozen, sorted(live, key=price))
        assert len(G) == len(B)
        if isinstance(answer, tuple):
            assert len(G-B) > cap  # Audit only, no query needed here.
            out.append(answer)
        else:
            assert len(answer-B) <= len(G-B)
            if len(G-B) <= cap:
                out.append(G)
            else:
                out.append((frozenset(sorted(B-G)[:cap+1]), frozenset(sorted(G-B)[:cap+1])))
    return out


def check(layout, B, rank, order, rng):
    E = frozenset(layout)
    n = len(E)
    prefix = [frozenset(layout[:i]) for i in range(n+1)]
    price = order.index
    requests = []
    for A in prefix:
        cap = rng.randrange(2)
        while cap and rng.randrange(8) == 0:
            cap *= 2
        requests.append((rank, B-A, E-(A ^ B), B & A, cap))
    got = capped(E, requests, price, rng)
    known = {i: (prefix[i]-B) | G for i, G in enumerate(got) if not isinstance(G, tuple)}
    for result, (_, frozen, live, rows, cap) in zip(got, requests):
        if isinstance(result, tuple):
            U, W = result
            winners = scan(rank, frozen | (rows-U), sorted(live-(rows-U), key=price))
            losers = rows - scan(rank, frozen, sorted(rows | W, key=price))
            truth = scan(rank, frozen, sorted(live, key=price))
            assert len(winners) == len(losers) == cap+1
            assert winners <= truth-rows and losers <= rows-truth
    assert 0 in known and n in known
    for l, r in zip(known, list(known)[1:]):
        assert known[l] <= known[r] and len(known[r]-known[l]) == r-l
        pool = sorted(known[r]-known[l], key=price)
        for i in range(l+1, r):
            _, frozen, live, _, _ = requests[i]
            fixed = known[l] & live
            recovered = fixed | scan(rank, frozen | fixed, [x for x in pool if x in live])
            assert recovered == scan(rank, frozen, sorted(live, key=price))

    # Ordinary prefix interpolation, knowing the final optimum.
    G = scan(rank, frozenset(), order)
    anchors = [i for i, A in enumerate(prefix) if rank(A)-len(G & A) <= requests[i][-1]]
    for l, r in zip(anchors, anchors[1:]):
        left = scan(rank, frozenset(), sorted(prefix[l], key=price))
        right = scan(rank, frozenset(), sorted(prefix[r], key=price))
        fixed = frozenset(left & right)
        pool = sorted((left | (prefix[r]-prefix[l]))-right, key=price)
        assert len(pool) <= r-l
        for i in range(l+1, r):
            base = fixed | (right & (prefix[i]-prefix[l]))
            recovered = base | scan(rank, base, [x for x in pool if x in prefix[i]])
            assert recovered == scan(rank, frozenset(), sorted(prefix[i], key=price))


if __name__ == '__main__':
    rng = Random(9661)
    for mask in range(64):
        columns = [1, 2, 4, mask & 7, mask >> 3]
        table = {a: len(greedy(columns, (), a)) for a in subsets(range(5))}
        for order in permutations(range(5)):
            check(rng.sample(range(5), 5), frozenset(range(3)), table.__getitem__, order, rng)
    for _ in range(400):
        B = frozenset(scan(vamos, frozenset(), rng.sample(range(8), 8)))
        check(rng.sample(range(8), 8), B, vamos, rng.sample(range(8), 8), rng)
    print('7680 binary and 400 Vamos cases')
