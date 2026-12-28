#!/usr/bin/env python3
"""Independent check of the decoder in Codex's LOAD_REPLAY note.

Codex's own script takes one block on three plus three labels and simple
edge sets.  Here there are several dated blocks, earlier blocks are
removed before a block is decoded, and selections are multisets.

For a random bipartite graph with edges winner -> outsider and dates that
never decrease along an edge, take a multiset E of edges inside blocks.
For every multiset F of graph edges with the same degrees, check that

  1. F has no edge between blocks,
  2. for every date i and every outsider root of date i, the set reached
     on the labels of date >= i (backwards along every edge, forwards
     along F) is the same as for E, and the same for the union of all F,
  3. that set is the least set containing the root, closed under
     predecessors among remaining labels, with equal degree sums.

Usage: check_load_replay_independent.py [side] [graphs] [seed]
"""
import itertools
import random
import sys


def reach(root, edges, forward, alive):
    seen = {root}
    grew = True
    while grew:
        grew = False
        for x, y in edges:
            if y in seen and x in alive and x not in seen:
                seen.add(x)
                grew = True
        for x, y in forward:
            if x in seen and y not in seen:
                assert y in alive
                seen.add(y)
                grew = True
    return frozenset(seen)


def main():
    side = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    graphs = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    winners = list(range(side))
    outsiders = list(range(side, 2 * side))
    stats = dict(graphs=0, selections=0, realisations=0, nonunique=0, replays=0, repeated=0)
    while stats["graphs"] < graphs:
        date = {v: rng.randrange(3) for v in winners + outsiders}
        edges = [(x, y) for x in winners for y in outsiders
                 if date[x] <= date[y] and rng.random() < 0.55]
        if not 3 <= len(edges) <= 9:
            continue
        stats["graphs"] += 1
        inside = [e for e in edges if date[e[0]] == date[e[1]]]
        by_load = {}
        for mult in itertools.product(range(3), repeat=len(edges)):
            load = [0] * (2 * side)
            for (x, y), k in zip(edges, mult):
                load[x] += k
                load[y] += k
            by_load.setdefault(tuple(load), []).append(mult)
        for _ in range(40):
            mult = [rng.choice((0, 0, 1, 1, 2)) if e in inside else 0 for e in edges]
            load = [0] * (2 * side)
            for (x, y), k in zip(edges, mult):
                load[x] += k
                load[y] += k
            family = by_load[tuple(load)]
            stats["selections"] += 1
            stats["nonunique"] += len(family) > 1
            stats["repeated"] += max(mult) > 1
            union = set()
            for other in family:
                stats["realisations"] += 1
                for e, k in zip(edges, other):
                    if k:
                        assert date[e[0]] == date[e[1]], "crossing realisation"
                        union.add(e)
            chosen = [e for e, k in zip(edges, mult) if k]
            for root in outsiders:
                i = date[root]
                alive = {v for v in date if date[v] >= i}
                want = reach(root, edges, chosen, alive)
                assert all(date[v] == i for v in want)
                assert reach(root, edges, union, alive) == want
                for other in family:
                    got = reach(root, edges, [e for e, k in zip(edges, other) if k], alive)
                    assert got == want
                    stats["replays"] += 1
                # least closed set with balanced degrees, by brute force
                rest = sorted(alive - {root})
                best = None
                for bits in range(1 << len(rest)):
                    u = {root} | {v for j, v in enumerate(rest) if bits >> j & 1}
                    if any(y in u and x in alive and x not in u for x, y in edges):
                        continue
                    net = sum(load[v] if v < side else -load[v] for v in u)
                    if net == 0 and (best is None or len(u) < len(best)):
                        best = u
                assert best == set(want), (best, want)
    print(", ".join("%d %s" % (v, k) for k, v in stats.items()))


if __name__ == "__main__":
    main()
