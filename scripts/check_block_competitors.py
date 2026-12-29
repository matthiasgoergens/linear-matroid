"""Check all prefix ideals and donor sets on small binary matroids."""
from collections import Counter
from itertools import combinations
from random import Random
from check_packet_splice import greedy


def subsets(s):
    for k in range(len(s)+1):
        for items in combinations(s, k):
            yield frozenset(items)


def check(rng, n, stats):
    true = list(range(n))
    proxy = rng.sample(true, n)
    E = frozenset(true)
    cols = [rng.randrange(1 << (n//2)) for _ in E]
    G, W = frozenset(greedy(cols, true)), frozenset(greedy(cols, proxy))
    D = W - G
    pred = []
    for x in true:
        pred.append({x}.union(*(pred[z] for z in range(x)
                                if proxy.index(z) < proxy.index(x) and rng.random() < .4)))
    rank = {s: len(greedy(cols, s)) for s in subsets(E)}
    support = {x: set().union(*(pred[z] for z in G
                               if rank[G - {z} | {x}] == len(G))) for x in D}
    for I in subsets(E):
        if any(not pred[z] <= I for z in I):
            continue
        order = [z for z in true if z in I] + [z for z in proxy if z not in I]
        V = greedy(cols, order)
        assert all(order.index(z) <= order.index(x) for x in E for z in pred[x])
        assert V - I <= W
        assert not any(support[x] <= I for x in D & V)
        for Y in subsets(W):
            loss = len(Y - (V - I))
            bill = rank[I | (W-Y)] - len(W-Y)
            assert loss <= bill
            stats['donor sets'] += 1
            stats['positive tight'] += 0 < loss == bill
        for T in subsets(E - I):
            assert len(V & T) <= rank[I | T] - rank[I]
            stats['target sets'] += 1
        stats['ideals'] += 1
    stats['inputs'] += 1


if __name__ == '__main__':
    rng = Random(371941)
    totals = Counter()
    for n in range(3, 10):
        for _ in range(40):
            check(rng, n, totals)
    print(totals)
