"""Charge retiring labels against a cover of changing improving exchanges."""
from collections import Counter
from functools import lru_cache
from random import Random
from check_batch_repair import greedy, scan, vamos


def cover(edges, weight):
    """Brute force. For an uncovered edge try each endpoint."""
    if not edges:
        return 0
    return min(weight[x] + cover({e for e in edges if x not in e}, weight)
               for x in min(edges))


def trial(cols, order, rng=None, steps=None, single=False):
    @lru_cache(None)
    def value(S):
        return vamos(S) if cols is None else len(greedy(cols, (), S))

    def rank(S):
        return value(frozenset(S))

    def inversions(fixed, live, B):
        return {(b, x) for b in B for x in live-B if order.index(x) < order.index(b)
                and rank(fixed | (B-{b}) | {x}) == len(fixed) + len(B)}

    labels = set(order)
    G = scan(rank, set(), order)
    fixed, edges = set(), set()
    history = []
    runs = set()
    previous = None
    live = labels.copy()
    weights = dict.fromkeys(labels, 1)
    stats = Counter(instances=1)
    while live:
        if steps is None:
            B = scan(rank, fixed, rng.sample(sorted(live), len(live)))
            retire = set(rng.sample(sorted(live), 1 if single else rng.randint(1, len(live))))
        else:
            B, retire = steps[len(history)]
            assert B <= live and retire and retire <= live
            assert rank(fixed | B) == len(fixed) + len(B) == len(G)
        if previous is not None:
            for x in B ^ previous:
                weights[x] += 1
        history.append((B, retire))
        for b, x in inversions(fixed, live, B):
            if b in retire or x in retire:
                edges.add((b, x))
                runs.add(((b, weights[b]), (x, weights[x])))
        fixed.update(retire & B)
        live -= retire
        previous = B - retire
        stats['steps'] += 1
    assert rank(fixed) == len(fixed) == len(G)
    ones = dict.fromkeys(labels, 1)
    cost = cover(edges, weights)
    unit = cover(edges, ones)
    final = cover(inversions(set(), labels, fixed), ones)
    misses = len(fixed-G)
    assert misses <= cost, (cols, order, fixed, G, edges, weights, cost)
    assert misses <= final
    assert {a for a,b in runs}.isdisjoint(b for a,b in runs)
    run_cost = cover(runs, dict.fromkeys({v for e in runs for v in e}, 1))
    half = cover(edges, {x: 1+(w-1)//2 for x,w in weights.items()})
    assert misses <= run_cost <= cost, (cols,order,history,misses,run_cost,cost)
    assert misses <= half <= cost, (cols, order, history, misses, half, cost)
    if steps is not None:
        assert len(steps) == len(history)
        return misses, unit, cost, final
    stats['half cheaper'] += half < cost
    stats['half beats final'] += half < final
    stats['runs beat half'] += run_cost < half
    stats['half beats runs'] += half < run_cost
    stats['runs cheaper'] += run_cost < cost
    stats['runs beat final'] += run_cost < final
    stats['misses'] += misses
    stats['positive switches'] += max(weights.values()) > 1
    stats['strictly better than final'] += cost < final
    stats['switch raises cover'] += unit < cost
    stats['unit bound fails'] += unit < misses
    stats['tight with switch premium'] += unit < cost == misses
    return stats


if __name__ == '__main__':
    # The unit cover can undercharge. The weighted cover can also beat
    # the final basis inversion cover. Pin down both cases explicitly.
    assert trial([12, 12, 4, 2, 11, 13, 3, 10], [2, 7, 1, 0, 3, 6, 4, 5], steps=[
        ({0,4,5,6}, {1}), ({3,4,5,6}, {4,5,7}), ({0,3}, {0,2,3,6})
    ]) == (4, 3, 4, 4)
    assert trial(None, [0, 7, 3, 6, 1, 2, 5, 4], steps=[
        ({0,2,6,7}, {1,5,6,7}), ({2,4}, {0,3}), ({2,4}, {2}), ({4}, {4})
    ]) == (2, 2, 3, 4)
    rng = Random(41702)
    total = Counter()
    for i in range(10000):
        n = 8 if i % 2 else rng.randrange(4, 13)
        cols = None if i % 2 else [rng.getrandbits(n//2) for _ in range(n)]
        total.update(trial(cols, rng.sample(range(n), n), rng))
    assert total['positive switches'] and total['switch raises cover']
    print('Random batches', dict(total))
    rng = Random(41702)
    total = Counter()
    for i in range(10000):
        n = 8 if i % 2 else rng.randrange(4, 13)
        cols = None if i % 2 else [rng.getrandbits(n//2) for _ in range(n)]
        total.update(trial(cols, rng.sample(range(n), n), rng, single=True))
    print('Singletons', dict(total))
