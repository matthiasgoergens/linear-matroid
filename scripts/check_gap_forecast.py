"""Check hindsight gap forecasts for every forward DAG on five labels.

The rank order is fixed up to relabelling. Signed forest imbalances and
an edge count should recover the component sets even with crossing arcs
available to the decoder. Each component sends one representative rank.
"""
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
from itertools import combinations


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def components(vertices, edges):
    """Weak components, ignoring the order on the labels."""
    groups = {x: frozenset([x]) for x in vertices}
    for x, y in edges:
        merged = groups[x] | groups[y]
        for v in merged:
            groups[v] = merged
    return frozenset(groups.values())


@lru_cache(None)
def decoder_table(vertices, edges):
    """Index every undirected forest using only the public graph and mask."""
    table = {}
    for forest in subsets(edges):
        parts = components(vertices, forest)
        if len(parts) + len(forest) != len(vertices):
            continue
        delta = Counter()
        for x, y in forest:
            delta[x] -= 1
            delta[y] += 1
        word = (len(forest), tuple(delta[x] for x in sorted(vertices)))
        table.setdefault(word, Counter())[parts] += 1
    return table


def check(order):
    stats = Counter()
    pos = {x: i for i, x in enumerate(order)}
    arcs = tuple(combinations(order, 2))
    checked_slots = set()
    for anchors in subsets(order):
        ranks = tuple(pos[x] for x in anchors)
        gap = {x: bisect_left(ranks, pos[x]) for x in order if x not in anchors}
        for dag in subsets(arcs):
            stats['DAGs with chain'] += 1
            internal = [(x, y) for x, y in dag
                        if x in gap and y in gap and gap[x] == gap[y]]
            all_parts = components(gap, internal)
            for limit in range(len(order) + 1):
                stats['thresholds tested'] += 1
                wanted = frozenset(c for c in all_parts if len(c) > limit)
                live = frozenset().union(*wanted)
                available = tuple((x, y) for x, y in dag if x in live and y in live)
                stats['with crossing arcs'] += any(gap[x] != gap[y] for x, y in available)
                table = decoder_table(live, available)
                messages = [match for match in table.values() if wanted in match]
                assert messages
                for match in messages:
                    # Every encoding forest spans the target components.
                    # Every decoding forest for the same word must do so too.
                    assert set(match) == {wanted}
                    stats['forest messages'] += 1
                    stats['nonunique forest'] += match[wanted] > 1
                for comp in wanted:
                    for rep in comp:
                        for x in comp:
                            if (anchors, rep, x) in checked_slots:
                                continue
                            checked_slots.add((anchors, rep, x))
                            # Exactly the earlier inserted anchors matter at
                            # arrival. Every subset can precede x in some run.
                            for earlier in subsets(ranks):
                                assert bisect_left(earlier, pos[x]) == bisect_left(earlier, pos[rep])
                                stats['insertion slots'] += 1
    assert stats['nonunique forest'] and stats['with crossing arcs']
    return stats


if __name__ == '__main__':
    print(check((2, 4, 0, 3, 1)))
