"""Rank-only sparse prefix search. Only least/greatest see date order.
Use separate IDs (parallel copies) for endpoints and dates.
"""
from itertools import combinations
from rank_pair import support, table
from table_route import build


def forced(rank, dates, jobs, least):
    bases = [dates.copy() for _ in jobs]
    for step in range(max((len(a) for a in jobs), default=0)):
        tests = {i: support(rank, bases[i], a[step]) - set(a[:step])
                 for i, a in enumerate(jobs) if step < len(a)}
        for i, j in zip(tests, least(list(tests.values())), strict=True):
            bases[i].remove(j)
            bases[i].add(jobs[i][step])
    return bases


def cover(tree):
    adj = {}
    for a, b, _ in tree:
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    sides = [[], []]
    todo = [(tree[0][0], None, 0)]
    while todo:
        x, parent, c = todo.pop()
        sides[c].append(x)
        todo.extend((y, x, 1-c) for y in adj[x] if y != parent)
    return min(sides, key=len)


def solve(rank, dates, ids, targets, k, least, greatest, rng):
    assert not dates.intersection(ids)
    rows = table(rank, dates, ids, least)
    tree, _ = build(rows, ids, dates, least, greatest, rng)
    edge = {j: (a, b) for a, b, j in tree}
    assert set(edge) == dates

    def search(vertices, keys, jobs):
        # Each job consists of target, anchors, unpivoted dates, fixed slots.
        if not jobs:
            return []
        if len(vertices) == 1:
            return [tuple(fixed.get(b, vertices[0]) for b in range(len(a)))
                    for _, a, _, fixed in jobs]
        if len(jobs[0][3]) == len(jobs[0][1]):
            return [tuple(fixed[b] for b in range(len(a))) for _, a, _, fixed in jobs]
        edges, nearest = build(rows, vertices, keys, least, greatest, rng)
        split = {j: (u, v) for u, v, j in edges}
        keys = set(split)
        sample = cover(edges)
        old = search(sample, keys, jobs)
        close = nearest({u for _, a, _, _ in jobs for u in a})
        missing = set(vertices)-set(sample)

        def mask(i, t):
            x, a, rem, _ = jobs[i]
            if any(rank(rem | {v}) == len(rem) or rank(rem | {u, v}) != len(rem)+1 for u, v in zip(a, t, strict=True)):
                return None
            return support(rank, rem | set(t), x) & rem & keys

        bad = [mask(i, t) for i, t in enumerate(old)]
        live = [i for i, s in enumerate(bad) if s]
        at = dict(zip(live, least([bad[i] for i in live]), strict=True))
        trials, tags = [], []
        for i, (x, a, rem, fixed) in enumerate(jobs):
            for b, u in enumerate(a):
                if b in fixed:
                    continue
                for z in ({close[u]} | set(split.get(at.get(i), ()))) & missing:
                    trials.append((x, a, rem, {**fixed, b: z}))
                    tags.append(i)
        buckets = [[t] for t in old]
        for i, t in zip(tags, search(vertices, keys, trials), strict=True):
            buckets[i].append(t)

        tests = {}
        for i, bucket in enumerate(buckets):
            for s, t in combinations(bucket, 2):
                if s != t:
                    tests[i, s, t] = {j for j in keys if any(rows[u][j] != rows[v][j]
                                                        for u, v in zip(s, t, strict=True))}
        first = dict(zip(tests, least(list(tests.values())), strict=True))
        out = []
        for i, bucket in enumerate(buckets):
            a = jobs[i][1]
            s = bucket[0]
            for t in bucket[1:]:
                if s == t:
                    continue
                j = first[i, s, t]
                diff = [b for b in range(len(a)) if rows[s[b]][j] != rows[t[b]][j]]
                if len(diff) > 1:
                    if all(rows[t[b]][j] == rows[a[b]][j] for b in diff):
                        s = t
                else:
                    mt = mask(i, t)
                    if mt is not None and j not in mt:
                        s = t
            out.append(s)
        return out

    ans = [()] * len(targets)
    for h in range(1, min(k, len(dates))+1):
        bases = forced(rank, dates, ans, least)
        errors = [support(rank, b, x) & dates for b, x in zip(bases, targets, strict=True)]
        live = [i for i, s in enumerate(errors) if s]
        at = dict(zip(live, least([errors[i] for i in live]), strict=True))
        tests = [(i, a) for i in live for a in
                 combinations((set(ans[i]) | set(edge[at[i]])) - {ids[0]}, h)]
        bases = forced(rank, dates, [a for _, a in tests], least)
        errs = [(support(rank, b, targets[i]) & dates) | {at[i]}
                for (i, _), b in zip(tests, bases, strict=True)]
        tasks = {}
        for (i, a), b, d in zip(tests, bases, least(errs), strict=True):
            if d == at[i] and d not in support(rank, b, targets[i]):
                tasks[i] = targets[i], a, b & dates, {}
        for i, t in zip(tasks, search(ids, dates, list(tasks.values())), strict=True):
            ans[i] = t
    return ans
