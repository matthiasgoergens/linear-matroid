"""Independent matching checks for the hidden-coordinate construction."""
from itertools import combinations, product
from collections import defaultdict


def check(a, k):
    d = 3*a-1
    def words(r):
        for support in combinations(range(d), r):
            for values in product(range(1, 2*k+1), repeat=r):
                x = [0]*d
                for i, v in zip(support, values):
                    x[i] = v
                yield tuple(x)

    ordinary = list(words(2*a))
    rows = list(words(2*a-1))
    slots = [(v, j) for v in rows for j in range(k)]
    assert len(ordinary) == len(slots)
    def erase(x, i):
        return x[:i]+(0,)+x[i+1:]
    edges = {s: [s] for s in slots}
    for x in ordinary:
        edges[x] = [(erase(x, i), j) for i in range(d) if x[i] for j in range(k)]

    def matchable(labels):
        taken = {}
        def add(start):
            queue = [(start, None)]
            prev = {}
            for x, old in queue:
                for s in edges[x]:
                    if s in prev:
                        continue
                    prev[s] = (x, old)
                    if s in taken:
                        queue.append((taken[s], s))
                        continue
                    while s is not None:
                        taken[s], s = prev[s]
                    return True
            return False
        return all(add(x) for x in labels)

    assert matchable(ordinary) and matchable(slots)
    pairs = set()
    for i in range(d):
        frozen = [s for s in slots if s[0][i]]
        groups = defaultdict(list)
        for x in ordinary:
            if x[i]:
                groups[erase(x, i)].append(x)
        winners = frozen + [x for g in groups.values() for x in g[:k]]
        assert len(winners) == len(slots) and matchable(winners)
        for v, g in groups.items():
            assert len(g) == 2*k
            for pair in combinations(g, 2):
                assert pair not in pairs
                pairs.add(pair)
            assert matchable(frozen+g[:k])
            for y in g[k:]:
                assert not matchable(frozen+g[:k]+[y])
                for b in g[:k]:
                    assert matchable(frozen+[x for x in winners[len(frozen):] if x != b]+[y])
        assert 6*len(groups)*k > 2*len(ordinary)
    print(f'a={a} k={k} n={2*len(ordinary)} worlds={d} distinct pairs={len(pairs)}')


if __name__ == '__main__':
    for size in [(2, 1), (2, 2), (3, 1)]:
        check(*size)
