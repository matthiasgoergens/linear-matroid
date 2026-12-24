"""Exhaustive ideal search for peeling. Also check antichain prediction lists."""
from itertools import combinations, product
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_cyclic_split import subsets


def check(order, oracle, rng):
    e = frozenset(order)
    rank = {s: oracle(s) for s in subsets(e)}
    pred = {x: set() for x in e}
    rate = rng.random()
    for i, x in enumerate(order):
        pred[x] = {y for y in order[:i] if rng.random() < rate}
    def close():
        for x in order:
            pred[x] = pred[x].union(*(pred[y] for y in pred[x]))
        return [s for s in rank if all(pred[x] <= s for x in s)]
    def graph(ideals):
        edges, bad = set(), set()
        for s in ideals:
            for x, y in combinations([a for a in e-s if pred[a] <= s], 2):
                r, t = rank[s | {x}], rank[s | {y}]
                if r != t:
                    bad.add(frozenset((x, y)))
                if r+t > rank[s]+rank[s | {x,y}]:
                    edges.add(frozenset((x, y)))
        return edges, bad

    ideals = close()
    # Largest circuit visible among labels available at a single ideal.
    width = dict.fromkeys(e, 1)
    for base in ideals:
        front = {x for x in e-base if pred[x] <= base}
        for t in subsets(front):
            if (t and rank[base|t] == rank[base] + len(t)-1
                    and all(rank[(base|t)-{x}] == rank[base|t] for x in t)):
                for x in t:
                    width[x] = max(width[x], len(t))
    g = scan(rank.__getitem__, frozenset(), order)
    edges, bad = graph(ideals)
    omega = max(len(s) for s in rank if all(frozenset(t) in edges for t in combinations(s, 2)))
    # Small test packet sizes so that both steps run on small instances.
    rest = set(e)
    packets = []
    size = rng.randrange(2, 5)
    for s in rank:
        if len(s) == size and s <= rest and all(not pred[x] & s for x in s) and all(
                frozenset(t) not in bad for t in combinations(s, 2)):
            packets.append([x for x in order if x in s])
            rest -= s
    found = False
    for cuts in product(range(size+1), repeat=len(packets)):
        fixed = frozenset(x for p, t in zip(packets, cuts) for x in p[:t])
        if rank[fixed] != len(fixed):
            continue
        h = fixed | scan(rank.__getitem__, fixed, [x for x in order if x in rest])
        found |= h == g
    assert found

    lost = set()
    cost = 0
    while len(lost) < len(e)-rank[e]:
        assert all(rank[s] <= len(s-lost) for s in ideals)
        s = next(s for s in ideals if rank[s] < len(s-lost))
        top = s.difference(*(pred[x] for x in s))
        assert top and not top & lost
        new, _ = graph(ideals)
        assert new <= edges
        assert all(frozenset(t) in new for t in combinations(top, 2))
        assert all(rank[s-u]+len(u) == rank[s]+1 for u in subsets(top) if u)
        assert all(len(top) <= width[x] for x in top)
        x = max(top, key=order.index)
        assert x not in g
        cost += len(top)-1
        pred[x].update(top-{x})
        lost.add(x)
        ideals = close()
    assert e-lost == g and cost <= (omega-1)*len(lost)
    assert cost <= sum(width[x]-1 for x in lost)
    return len(packets), cost


def packet_obstruction():
    a, b, c, d, e, f = range(6)
    cols = [4, 1, 4, 2, 3, 1]
    pred = [set(), set(), {a}, {b, c}, {b}, {e}]
    for s in subsets(range(6)):
        if all(pred[x] <= s for x in s):
            assert len(greedy(cols, (), s)) == min(3, 1+len(s & {a,c,e}), len(s-{c}))
    assert set(greedy(cols, (), range(6))) == {a,b,d}
    assert len(greedy(cols, (), [b,e,f])) == 2


if __name__ == '__main__':
    packet_obstruction()
    rng = Random(342)
    totals = [0, 0]
    for i in range(2000):
        n = 8 if i % 4 == 0 else rng.randrange(1, 10)
        cols = [rng.getrandbits(rng.randrange(6)) for _ in range(n)]
        oracle = vamos if i % 4 == 0 else lambda s: len(greedy(cols, (), s))
        result = check(rng.sample(range(n), n), oracle, rng)
        totals = [a+b for a, b in zip(totals, result)]
    print('2000 cases, packets and peel comparisons', totals)
