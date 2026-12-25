"""Compare a local MST audit with the emission log, then run without a log."""
from random import Random

from check_run_frontier import check
from flush_frontier import Frontier, Rows


def terminal(last, tree, live, local, adj, ends, labels, exceptions):
    # As in the graph harness, edge IDs are strict weight ranks.
    nbr = {v: [] for v in local}
    for e in tree:
        a, b = (labels[u] for u in ends[e])
        nbr[a].append((b, e))
        nbr[b].append((a, e))
    high = {last: -1}
    todo = [last]
    while todo:
        u = todo.pop()
        for v, e in nbr[u]:
            if v not in high:
                high[v] = max(high[u], e)
                todo.append(v)
    assert high.keys() == local
    # Never scan an attached dead supervertex. Its bottleneck is zero
    # in the mathematical convention, -1 for zero-based ranks here.
    flags = set()
    for u in live:
        for e in adj[u]:
            if e in exceptions or e >= high[u]:
                continue
            a, b = ends[e]
            if labels[b if u == a else a] not in local:
                flags.add(e)
    return flags


if __name__ == '__main__':
    rng = Random(20261225)
    for scale in (1, 2, 32):
        old = new = 0
        for _ in range(1000):
            n = rng.randrange(2, 90)
            edges = [rng.sample(range(n), 2) for _ in range(rng.randrange(1, 6*n))]
            args = n, edges, rng.randrange(2, n+1), scale
            old += check(*args, frontier=Frontier)
            expected = check(*args, frontier=Frontier, terminal=terminal)
            assert expected == check(*args, frontier=Rows, terminal=terminal)
            new += expected
        print(scale, '1000 graphs, log flags', old, 'tree flags', new)
