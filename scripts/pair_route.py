"""Closest pair XOR for binary tables with one split per date.
Only least/greatest see the hidden order. Structural work is free.
Stored rows have distinct integer IDs 0,...,r-1 and distinct vectors.
"""
from table_route import build


def pairs(stored, targets, columns, least, greatest, rng):
    data = dict(enumerate(stored))

    def solve(ids, dates):
        if len(ids) == 1:
            return [(ids[0], ids[0])] * len(targets)
        tree, search = build(data, ids, dates, least, greatest, rng)
        split = {j: (a, b) for a, b, j in tree}
        if len(split) != len(tree):
            raise ValueError('a date splits multiple classes')
        keys = set(split)
        paths = {}
        for a in ids:
            paths[a, a] = set()
        for a, b, j in tree:
            left = [x for x in ids if (x, a) in paths]
            right = [y for y in ids if (y, b) in paths]
            for x in left:
                for y in right:
                    paths[x, y] = paths[y, x] = paths[x, a] | paths[b, y] | {j}

        sample = rng.sample(ids, len(ids)//2)
        answer = solve(sample, keys)
        small, nearest = build(data, sample, keys, least, greatest, rng)
        sampled = {j for _, _, j in small}
        rest = list(set(ids) - set(sample))
        anchors = nearest(rest)
        dep = least([{j for j in keys if data[x][j] != data[anchors[x]][j]}
                     for x in rest])
        child = {}
        missing = {}
        for x, j in zip(rest, dep, strict=True):
            child.setdefault(j, []).append(x)
            missing[x] = child[j]

        def errors(i, a, b):
            return {j for j in keys if data[a][j] ^ data[b][j] != targets[i][j]}

        bad = {i: errors(i, *ab) for i, ab in enumerate(answer)}
        live = [i for i in bad if bad[i]]
        at = least([bad[i] for i in live])
        jobs, tests = [], []
        for i, j in zip(live, at, strict=True):
            if j in sampled:
                continue
            a, b = answer[i]
            u, v = split[j]
            jobs.append((i, j, u if u in missing else v))
            tests.extend(paths[s, t] | {j} for s, t in ((a, b), (a, u), (b, u)))

        checks = iter(least(tests))
        queries = {}
        for i, j, u in jobs:
            equal, left, right = [next(checks) == j for _ in range(3)]
            if not (equal or left or right):
                continue
            # If both u and v are unsampled, one can be in the represented
            # child. Only the missing child has departure j. When neither
            # child is represented the whole parent has the same departure.
            block = child[j] if j in child else missing[u]
            for x in block:
                tag = len(stored) + len(queries)
                data[tag] = {c: targets[i][c] ^ data[x][c] for c in keys}
                queries[tag] = i, x

        mates = search(list(queries))
        trials = [(i, x, mates[tag]) for tag, (i, x) in queries.items()]
        for tag in queries:
            del data[tag]
        candidates = {}
        for i, x, y in trials:
            err = errors(i, x, y)
            if not err:
                answer[i] = x, y
                candidates[i] = None
            elif candidates.setdefault(i, {}) is not None:
                candidates[i][x, y] = err
        buckets = {i: {} for i, q in candidates.items() if q}
        tests = [(i, pair, err) for i in buckets for pair, err in candidates[i].items()]
        for (i, pair, _), c in zip(tests, least([t[2] for t in tests]), strict=True):
            buckets[i][c] = pair
        for i, c in zip(buckets, greatest([set(b) for b in buckets.values()]), strict=True):
            answer[i] = buckets[i][c]
        return answer

    return solve(list(data), columns)
