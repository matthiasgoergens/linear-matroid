"""Enumerate mixed anchored peels on binary and Vámos instances.

The rank and order oracles use exponential tables. Only the extremum of
the chosen frontier is charged in the comparison model.
"""
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_cyclic_split import subsets


def width(rank, pred):
    """Largest simultaneous circuit per label, before any peels."""
    e = frozenset(pred)
    result = dict.fromkeys(e, 1)
    for base in rank:
        if any(not pred[x] <= base for x in base):
            continue
        front = {x for x in e-base if pred[x] <= base}
        for t in subsets(front):
            if (t and rank[base|t] == rank[base]+len(t)-1
                    and all(rank[(base|t)-{x}] == rank[base|t] for x in t)):
                for x in t:
                    result[x] = max(result[x], len(t))
    return result


def witnesses(rank, pred):
    """Frontiers of inclusion-minimal losing ideals for every anchor."""
    result = {x: [] for x in pred}
    for a in rank:
        if any(not pred[y] <= a for y in a):
            continue
        t = a.difference(*(pred[y] for y in a))
        for x in t:
            if (rank[a] == rank[a-{x}] and
                    all(rank[a-{y}] > rank[a-{x,y}] for y in t-{x})):
                assert all(rank[a-u]+len(u) == rank[a]+1 for u in subsets(t) if u)
                result[x].append(t)
    return result


def check(order, oracle, rng):
    e = frozenset(order)
    primal = {s: oracle(s) for s in subsets(e)}
    dual = {s: len(s)+primal[e-s]-primal[e] for s in primal}
    answer = scan(primal.__getitem__, frozenset(), order)
    rate = rng.random()**2
    pred = {x: {y for y in order[:i] if rng.random() < rate}
            for i, x in enumerate(order)}

    def close():
        for x in order:
            pred[x] = pred[x].union(*(pred[y] for y in pred[x]))
        return {x: {y for y in e if x in pred[y]} for x in e}

    succ = close()
    prev = [width(primal, pred), width(dual, succ)]
    previous_opts = None
    budget = None
    cost = 0
    steps = [0, 0]
    previous = e
    while True:
        winners = {x for x in e if primal[e-succ[x]] > primal[e-succ[x]-{x}]}
        losers = {x for x in e if primal[frozenset(pred[x])|{x}] == primal[frozenset(pred[x])]}
        assert winners <= answer and losers.isdisjoint(answer)
        live = e-winners-losers
        assert live <= previous
        opts = [witnesses(primal, pred), witnesses(dual, succ)]
        for rev, options in enumerate(opts):
            sizes = {x: max(map(len, options[x]), default=1) for x in e}
            if previous_opts is None:
                assert sizes == prev[rev]
            assert all(sizes[x] <= prev[rev][x] for x in e)
            if previous_opts is not None:
                for v in e:
                    for new in options[v]:
                        assert any(new <= old for old in previous_opts[rev][v])
            prev[rev] = sizes
            for v in live:
                assert options[v] and all(t <= live and len(t) >= 2 for t in options[v])
        previous_opts = opts
        if budget is None:
            budget = {x: min(prev[0][x], prev[1][x])-1 for x in e}
        if not live:
            assert winners == answer and cost <= sum(budget.values())
            return cost, steps
        x = min(live, key=lambda v: (budget[v], v))
        choices = [(len(t), rev, t) for rev, options in enumerate(opts) for t in options[x]]
        size, rev, t = min(choices, key=lambda w: w[0])
        y = (min if rev else max)(t, key=order.index)
        assert (y in answer) == bool(rev)
        assert size-1 <= budget[x] <= budget[y]
        cost += size-1
        steps[rev] += 1
        if rev:
            for z in t-{y}:
                pred[z].add(y)
        else:
            pred[y].update(t-{y})
        previous = live-{y}
        succ = close()


if __name__ == '__main__':
    rng = Random(3371)
    total = [0, 0, 0, 0]
    for i in range(2000):
        n = 8 if i % 4 == 0 else rng.randrange(1, 10)
        cols = [rng.getrandbits(rng.randrange(6)) for _ in range(n)]
        oracle = vamos if i % 4 == 0 else lambda s: len(greedy(cols, (), s))
        cost, (p, d) = check(rng.sample(range(n), n), oracle, rng)
        for j, v in enumerate((cost, p, d, int(bool(p and d)))):
            total[j] += v
    print('2000 cases, comparisons, primal steps, dual steps, mixed cases', total)


def bridge(m):
    # Two groups of m pairs followed by the two bridge labels.
    from itertools import combinations
    e = frozenset(range(4*m+2))
    r = frozenset(range(2*m))
    b = frozenset(range(2*m, 4*m))
    ports = e-r-b
    def counts(s, start):
        return [len(s & {i, i+1}) for i in range(start, start+2*m, 2)]
    def oracle(s):
        red = counts(s, 0)
        blue = counts(s, 2*m)
        hb = sum(t > 0 for t in blue)
        return (sum(t > 0 for t in red) + min(m-1, hb)
                + min(2, (2 in red) + (hb == m) + len(ports & s)))
    rank = {s: oracle(s) for s in subsets(e)}
    dual = {s: len(s)+rank[e-s]-rank[e] for s in rank}
    pred = {x: r if x in b else set() for x in e}
    succ = {x: b if x in r else set() for x in e}
    primal_width = width(rank, pred)
    dual_width = width(dual, succ)
    assert all(primal_width[x] <= 4 and dual_width[x] >= m for x in r)
    assert all(dual_width[x] <= 4 and primal_width[x] >= m for x in b)
    edges = set()
    for s in rank:
        if any(not pred[x] <= s for x in s):
            continue
        for x, y in combinations([v for v in e-s if pred[v] <= s], 2):
            if rank[s|{x}] + rank[s|{y}] > rank[s]+rank[s|{x,y}]:
                edges.add(frozenset((x,y)))
    assert all(frozenset((x,y)) in edges for x in r|b for y in ports)


if __name__ == '__main__':
    for m in (2,3):
        bridge(m)
