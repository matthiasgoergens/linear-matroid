"""Check directed reach against every degree realisation and minimum closed cuts."""
from itertools import product, permutations
from collections import defaultdict


def reach(root, graph, selected):
    seen = {root}
    while True:
        more = {x for x, y in graph if y in seen} | {y for x, y in selected if x in seen}
        if more <= seen:
            return frozenset(seen)
        seen.update(more)


def loads(edges):
    return tuple(sum((i == x) - (i == y) for x, y in edges) for i in range(6))


def check():
    cases = families = multiple = matched = strict = 0
    all_edges = list(product(range(3), range(3, 6)))
    masks = [frozenset(i for i in range(6) if b >> i & 1) for b in range(64)]
    for graph_mask in range(512):
        graph = [e for i, e in enumerate(all_edges) if graph_mask >> i & 1]
        cuts = [u for u in masks if all(y not in u or x in u for x, y in graph)]
        by_load = defaultdict(list)
        for bits in product((0, 1), repeat=len(graph)):
            chosen = [e for e, bit in zip(graph, bits) if bit]
            by_load[loads(chosen)].append(chosen)
        for net, choices in by_load.items():
            families += 1
            multiple += len(choices) > 1
            union = set().union(*choices)
            zeros = [u for u in cuts if sum(net[x] for x in u) == 0]
            for root in range(3, 6):
                expected = frozenset.intersection(*(u for u in zeros if root in u))
                assert reach(root, graph, union) == expected
                for chosen in choices:
                    assert reach(root, graph, chosen) == expected
                    cases += 1
        for perm in permutations(range(3, 6)):
            matching = list(enumerate(perm))
            if not set(matching) <= set(graph):
                continue
            for root in range(3, 6):
                full = len(reach(root, graph, matching)) == 6
                hall = all(len({x for x, y in graph if y in s}) > len(s)
                           for s in masks if root in s and s < {3, 4, 5})
                assert full == hall
                matched += 1
                strict += full
    print(cases, 'replays,', families, 'degree vectors,', multiple, 'nonunique,',
          matched, 'rooted matching tests,', strict, 'full')


if __name__ == '__main__':
    check()
