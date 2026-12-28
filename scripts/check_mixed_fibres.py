"""Check mixed sample fibres and thinning identities by exact enumeration."""
from collections import Counter
from itertools import combinations, product
from math import comb

from check_batch_repair import scan, vamos
from check_circuit_birth import binary


def subsets(items):
    for k in range(len(items) + 1):
        yield from map(frozenset, combinations(items, k))


def graph(rank, order, a):
    """Neighbour lists for eligible vertices only, cheapest first."""
    r = rank(a)
    inside = {y for y in a if rank(a - {y}) < r}
    outside = {x for x in order if x not in a and rank(a | {x}) == r}
    adj = {v: set() for v in inside | outside}
    for x in outside:
        for y in inside:
            if order.index(x) < order.index(y) and rank((a - {y}) | {x}) == r:
                adj[x].add(y)
                adj[y].add(x)
    return adj


def check(rank, order):
    ground = frozenset(order)
    masks = list(subsets(order))
    graphs = {a: graph(rank, order, a) for a in masks}
    fibres = 0
    for b in masks:
        surprises = {}
        for s in masks:
            winners = scan(rank, b - s, [x for x in order if x in s])
            surprises[s] = (b & s) ^ winners

        for j in masks:
            adj = graphs[b ^ j]
            if not j <= adj.keys() or any(adj[v] & j for v in j):
                assert j not in surprises.values()
                continue
            fibres += 1
            optional = {v for v in adj if v not in j and not adj[v] & j}
            forbidden = ground - j - optional
            # Compare every coefficient of activity^k * drop_probability^h
            # after multiplying both conditional expectations by the
            # independence polynomial. This checks all sampling rates.
            blocked, idle = Counter(), Counter()
            for z in subsets(optional):
                if any(adj[v] & z for v in z):
                    continue
                s = j | z
                assert surprises[s] == j
                potential = {x for x in order if x in surprises[s | {x}]}
                nbr = {v for v in optional if adj[v] & z}
                assert potential == j | forbidden | nbr
                unblocked = optional - z - nbr
                for v in nbr:
                    blocked[len(z), len(adj[v] & z)] += 1
                for v in unblocked:
                    d = len(adj[v] & unblocked)
                    for h in range(1, d + 1):
                        idle[len(z) + h, h] += comb(d, h)
            assert blocked == idle
        # Converse for every actual sample, including impossible proposals
        # that would be missed by enumerating independent sets alone.
        for s, j in surprises.items():
            adj = graphs[b ^ j]
            assert j <= s <= adj.keys() and all(not adj[v] & s for v in s)
    return len(masks)**2, fibres


if __name__ == '__main__':
    cases = [check(binary(cols), list(range(4))) for cols in product(range(4), repeat=4)]
    cases.append(check(binary([1, 2, 4, 3, 5, 6, 7]), [3, 1, 5, 2, 6, 0, 4]))
    cases.append(check(vamos, [6, 1, 3, 7, 0, 2, 4, 5]))
    print(sum(n for n, _ in cases), 'prediction/sample pairs and',
          sum(f for _, f in cases), 'nonempty fibres passed')
