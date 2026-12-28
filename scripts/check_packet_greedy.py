"""Exhaust sibling orders on small packet partitions and check every child minor."""
from itertools import combinations, permutations
from random import Random
from check_boundary import greedy
from check_batch_repair import vamos


def subsets(s):
    return [frozenset(t) for k in range(len(s)+1) for t in combinations(s, k)]


def trial(rank, packets):
    ids = frozenset(range(len(packets)))
    ground = frozenset.union(*packets)
    r = {s: rank(s) for s in subsets(ground)}
    f = {s: r[frozenset().union(*(packets[i] for i in s))] for s in subsets(ids)}
    tables = {}
    for b in r:
        if len(b) == r[b] == r[ground]:
            counts = tuple(len(b & p) for p in packets)
            tables.setdefault(counts, set()).add(b)
    total = 0
    for order in permutations(range(len(ids))):
        prefix, x = frozenset(), {}
        for i in order:
            x[i] = f[prefix | {i}] - f[prefix]
            prefix |= {i}
        tight = [s for s in f if f[s] == sum(x[i] for i in s)]
        needs = {(i, j) for i in ids for j in ids-{i}
                 if all(i not in s or j in s for s in tight)}

        def visit(lo, live):
            live = list(live)
            for i in live.copy():
                full = lo.union(live)
                if f[lo | {i}]-f[lo] == f[full]-f[full-{i}]:
                    assert x[i] == f[lo | {i}]-f[lo]
                    live.remove(i)
            if not live:
                return
            for i in live:
                assert any((i, j) in needs or (j, i) in needs for j in live)
            mid = len(live)//2
            left = lo.union(live[:mid])
            pivot = live[mid]
            assert x[pivot] == f[left | {pivot}]-f[left]
            visit(lo, live[:mid])
            visit(left | {pivot}, live[mid+1:])

        visit(frozenset(), order)
        bases = tables[tuple(x[i] for i in range(len(ids)))]
        earlier = frozenset()
        for i in order:
            p = packets[i]
            expected = {s for s in subsets(p)
                        if len(s) == x[i] == r[earlier | s]-r[earlier]}
            assert expected == {b & p for b in bases}
            earlier |= p
        total += 1
    return total


if __name__ == '__main__':
    rng = Random(765)
    total = 0
    for _ in range(80):
        k = rng.randrange(2, 6)
        ids = rng.sample(range(8), 8)
        ends = [0] + sorted(rng.sample(range(1, 8), k-1)) + [8]
        groups = [frozenset(ids[a:b]) for a, b in zip(ends, ends[1:])]
        cols = rng.choices(range(16), k=8)
        total += trial(lambda s: len(greedy(cols, (), s)), groups)
        total += trial(vamos, groups)
    print('Sibling orders checked:', total)
