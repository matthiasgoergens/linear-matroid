"""Stress the pathwise fractional certificate with tiny sample budgets.
Labels are named by true rank. Record all requested orientations directly.
Only the audit sees the selected subgraphs. One unit is eight tickets.
"""
from collections import Counter, defaultdict
from itertools import combinations
from random import Random
from check_simultaneous_packs import layout


def trial(rng, counts, sparse):
    n = rng.randrange(12, 60)
    labels = range(n)
    trees = []
    for _ in range(9):
        subset = [x for x in labels if rng.random() < .9]
        stages = layout(len(subset), rng)
        if sparse:
            # Common groups at different scales in otherwise different trees.
            offset = rng.randrange(5)
            stages = [[tuple((l, (x+offset) >> l) for l in range(j, 7))
                       for x in subset] for j in (2, 3, 4, 5)]
        trees.append((rng.randrange(1, 4), subset, stages))
    incident = {x: [i for i, (w, u, _) in enumerate(trees) if x in u
                    for _ in range(w)] for x in labels}
    reach = [1 << x for x in labels]

    def compare(a, b):
        if 0 <= a < n and 0 <= b < n:
            reach[min(a, b)] |= 1 << max(a, b)

    reps = [list(labels), list(labels)]
    replay = []
    j = 1
    while n >= 2**(j+1):
        blocks, paths = {}, {}
        co = Counter()
        for i, (w, u, stages) in enumerate(trees):
            path = dict(zip(u, stages[min(j, len(stages))-1]))
            paths[i] = path
            by = defaultdict(list)
            for x in u:
                by[path[x]].append(x)
            for x in u:
                blocks[i, x] = by[path[x]]
            for group in by.values():
                for e in combinations(group, 2):
                    co[e] += w
        for (x, y), mass in co.items():
            if mass >= 4:
                compare(reps[0][x], reps[1][y])
                compare(reps[0][y], reps[1][x])
        for side in range(2):
            old = reps[side]
            freq = Counter(v for v in old if v in labels)
            cap = 2**(j+1)
            keep = {a for a in freq if freq[a] > cap}
            keep.update(rng.sample(sorted(freq), min(len(freq), n//cap)))
            assert len(keep) <= n//2**j
            sign = 1-2*side
            absent = n if not side else -1
            new = []
            for x in labels:
                drawn = rng.choices(incident[x], k=3) if incident[x] else []
                options = {old[z] for i in drawn for z in blocks[i, x] if old[z] in keep}
                if old[x] in keep:
                    options.add(old[x])
                for v in options:
                    compare(old[x], v)
                v = min((sign*v for v in options if sign*v >= sign*old[x]),
                        default=sign*absent)*sign
                for a in options:
                    compare(a, v)
                new.append(v)
                counts['missing'] += v == absent
            replay.append((side, old, new, reps[1-side], paths, blocks, keep, cap))
            reps[side] = new
        j += 1
    for a in reps[0]:
        for b in reps[1]:
            compare(a, b)
    for x in reversed(labels):
        for y in range(x+1, n):
            if reach[x] >> y & 1:
                reach[x] |= reach[y]

    # Select independently on each tree, allowing requests other than
    # those that eventually earn full coverage.
    mass, deleted = Counter(), Counter()
    menu = {e for e in combinations(labels, 2) if rng.random() < (.045 if sparse else 1)}
    for i, (w, u, _) in enumerate(trees):
        graph = {e for e in combinations(u, 2) if e in menu and rng.random() < .78}
        for e in graph:
            mass[e] += w
        live = set(u)
        for side, old, new, dst, paths, blocks, keep, cap in replay:
            path = paths[i]
            sign = 1-2*side
            arcs = {(y, x) if side else (x, y) for x, y in graph}
            bad = {}
            for x, y in arcs:
                if x in live and y in live and path[x] != path[y]:
                    assert sign*old[x] < sign*dst[y]
                    if sign*new[x] >= sign*dst[y]:
                        bad[x] = y
            groups = defaultdict(dict)
            L = 2
            for x, y in bad.items():
                keys = sorted({sign*old[z] for z in blocks[i, x]
                               if old[z] in labels and sign*old[z] >= sign*old[x]})
                if any(sign*a in keep and a < sign*new[x] for a in keys):
                    counts['better'] += 1
                elif len(keys) >= L and all(sign*a not in keep for a in keys[:L]):
                    counts['skip'] += 1
                else:
                    assert old.count(old[x]) <= cap
                    assert sum(a < sign*dst[y] for a in keys) < L
                    cut = next((e for e in path[x] if e not in path[y]), None)
                    if cut is None:
                        cut = next(e for e in reversed(path[y]) if e not in path[x])
                    groups[cut, cut in path[x]][sign*old[x]] = (x, y)
                    counts['thin'] += 1
                deleted[x] += w
            for group in groups.values():
                rows = [group[a] for a in sorted(group)[::L]]
                for (x, y), (z, _) in combinations(rows, 2):
                    assert path[x] == path[z] and (z, y) not in arcs
                    counts['corners'] += 1
            live.difference_update(bad)
    for (x, y), total in mass.items():
        if not (reach[x] >> y & 1):
            assert total < 4 + deleted[x] + deleted[y]
            counts['mass_checks'] += 1
        if total >= 8 and deleted[x] < 2 and deleted[y] < 2:
            assert reach[x] >> y & 1
            counts['certified'] += 1
    counts['cases'] += 1


if __name__ == '__main__':
    rng = Random(185)
    counts = Counter()
    for _ in range(300):
        trial(rng, counts, _ % 2)
    print(dict(counts))
