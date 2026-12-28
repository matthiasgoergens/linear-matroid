"""Check the 7/29 deletion algorithm and both two-forest finishes."""
from collections import Counter
from itertools import product
from random import Random

from check_batch_repair import scan, vamos
from check_circuit_birth import binary
from predecessor_forest import compress


def transpose(graph):
    rev = {}
    for x, nbrs in graph.items():
        for y in nbrs:
            rev.setdefault(y, set()).add(x)
    return rev


def prune(graph):
    graph = {x: set(a) for x, a in graph.items() if a}
    m = sum(map(len, graph.values()))
    rev = transpose(graph)
    flip = len(rev) > len(graph)
    if flip:
        graph, rev = rev, graph
    omit = set()
    # A removal can increase another fee by changing a degree from 4 to 3.
    while True:
        more = next((y for y, nbrs in rev.items() if y not in omit and
                     sum(2 if len(graph[x]) == 3 else int(len(graph[x]) >= 4)
                         for x in nbrs) >= 4), None)
        if more is None:
            break
        omit.add(more)
        for x in rev[more]:
            graph[x].remove(more)
    bad = {x for x, a in graph.items() if len(a) >= 3}
    assert 29 * (len(bad) + len(omit)) <= 7*m
    return (omit, bad, flip) if flip else (bad, omit, flip)


def trial(rank, basis, order, rng, counts):
    pos = {x: i for i, x in enumerate(order)}
    s = {i for i in basis if rng.randrange(5)}
    nonrows = set(order) - basis
    graph = {x: {i for i in s if pos[x] < pos[i] and
                 rank(basis - {i} | {x}) == len(basis)} for x in nonrows}
    high = {x for x, a in graph.items() if len(a) >= 5}
    dropped, forced, dual = prune({x: a for x, a in graph.items() if x not in high})
    dropped |= high
    frozen = (basis-s) | forced
    rows = s-forced
    kept = nonrows-dropped
    live = rows | kept

    def minor(t):
        return rank(frozen | t) - len(frozen)

    if dual:
        def oracle(t):
            return len(t) + minor(live-t) - len(rows)
        ref, outside, sign = kept, rows, -1
    else:
        oracle, ref, outside, sign = minor, rows, kept, 1
    def less(i, j):
        return sign*pos[i] < sign*pos[j]
    pred = {b: set() for b in ref}
    for x in outside:
        support = {b for b in ref if oracle(ref-{b} | {x}) == len(ref)}
        pred[x] = {b for b in support if less(b, x)}
        assert len(support - pred[x]) <= 2
    answer = compress(oracle, ref, pred, less, rng)
    assert answer is not None
    if dual:
        answer = live-answer
    assert answer == scan(rank, frozen, [x for x in order if x in live])
    projected = scan(rank, frozen, order)
    assert projected <= answer | dropped
    assert projected <= scan(rank, set(), order)
    assert 29*(len(s)-len(rows)+len(dropped)) <= sum(
        min(29, 7*len(a)) for a in graph.values())
    counts['dual' if dual else 'primal'] += 1
    counts['row contractions'] += bool(forced)
    counts['column omissions'] += bool(dropped)


if __name__ == '__main__':
    for masks in product(range(16), repeat=4):
        g = {x: {y for y in range(4) if m >> y & 1} for x, m in enumerate(masks)}
        a, b, flipped = prune(g)
        h = {x: g[x]-b for x in g.keys()-a}
        assert all(len(t) <= 2 for t in (transpose(h) if flipped else h).values())
    rng = Random(297)
    counts = Counter()
    for _ in range(3000):
        trial(vamos, scan(vamos, set(), rng.sample(range(8), 8)),
              rng.sample(range(8), 8), rng, counts)
        r, c = rng.randrange(3, 10), rng.randrange(3, 10)
        vec = [1 << i for i in range(r)] + [rng.randrange(1 << r) for _ in range(c)]
        trial(binary(vec), set(range(r)), rng.sample(range(r+c), r+c), rng, counts)
    print('65536 graphs, 6000 projections', counts)
