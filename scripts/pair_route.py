"""Closest two-term sums for prime-field tables with one split per date.
Only least/greatest see the hidden order. Structural work is free.
Stored rows have distinct integer IDs 0,...,r-1 and distinct vectors.
"""
from table_route import build


def pairs(stored, targets, columns, least, greatest, rng, prime=2, coeff=None):
    if coeff is None:
        coeff = [(1, 1)] * len(targets)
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
            f, g = coeff[i]
            return {j for j in keys if
                    (f * data[a][j] + g * data[b][j]) % prime != targets[i][j]}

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
            a, b = answer[i]
            f, g = coeff[i]
            l, r = split[j]
            if equal and (f + g) % prime == 0:
                options = [(l, r), (r, l)]
            else:
                options = [(s, t) for s in ((l, r) if left else (a,))
                           for t in ((l, r) if right else (b,))]
            if not any((f*data[s][j] + g*data[t][j]) % prime == targets[i][j]
                       for s, t in options):
                continue
            # If both u and v are unsampled, one can be in the represented
            # child. Only the missing child has departure j. When neither
            # child is represented the whole parent has the same departure.
            block = child[j] if j in child else missing[u]
            for x in block:
                for rev in range(1 if f == g else 2):
                    fixed, free = (g, f) if rev else (f, g)
                    tag = len(stored) + len(queries)
                    data[tag] = {c: (targets[i][c] - fixed*data[x][c])
                                 * pow(free, -1, prime) % prime for c in keys}
                    queries[tag] = i, x, rev

        mates = search(list(queries))
        trials = [(i, mates[tag], x) if rev else (i, x, mates[tag])
                  for tag, (i, x, rev) in queries.items()]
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


def endpoints(stored, targets, columns, least, greatest, rng, prime):
    """Use arbitrary coefficients. Stored table includes zero at index 0.
    Every date splits exactly one class and each prefix's different
    nonzero vectors are independent. Normalize before calling.
    Returns endpoint IDs. Their span absorbs all scalar factors.
    """
    data = dict(enumerate(stored + targets))
    tree, search = build(data, list(range(len(stored))), columns, least, greatest, rng)
    split = {j: (a, b) for a, b, j in tree}
    assert len(split) == len(columns)
    ids = list(range(len(stored), len(data)))
    anchor = search(ids)
    ans = [(0, anchor[i]) for i in ids]
    errors = {i: {j for j in columns if data[i][j] != data[anchor[i]][j]} for i in ids}
    live = [i for i in ids if errors[i]]
    at = least([errors[i] for i in live])
    # Only compare anchor and splitting parent with zero and each other.
    adj = {x: [] for x in range(len(stored))}
    for u, v, c in tree:
        adj[u].append((v, c))
        adj[v].append((u, c))
    paths = {0: set()}
    todo = [0]
    while todo:
        a = todo.pop()
        for b, c in adj[a]:
            if b not in paths:
                paths[b] = paths[a] | {c}
                todo.append(b)
    tests = []
    for i, j in zip(live, at, strict=True):
        u, _ = split[j]
        a = anchor[i]
        tests.extend([paths[a] | {j}, paths[u] | {j}, (paths[u] ^ paths[a]) | {j}])
    checks = iter(least(tests))
    jobs, coeff = [], []
    for i, j in zip(live, at, strict=True):
        zero, root, same = [next(checks) == j for _ in range(3)]
        u, v = split[j]
        if zero:
            assert not root
            f = data[i][j] * pow(data[u][j] - data[v][j], -1, prime) % prime
            g = (-f) % prime
        elif same:
            f = (data[i][j] - data[v][j]) * pow(data[u][j] - data[v][j], -1, prime) % prime
            g = (1-f) % prime
        elif root:
            f, g = 1, (data[i][j] - data[anchor[i]][j]) % prime
        else:
            continue
        assert f and g
        coeff.append((f, g))
        jobs.append(i)
    best = pairs(stored, [data[i] for i in jobs], columns, least, greatest, rng, prime, coeff)
    for i, pair in zip(jobs, best, strict=True):
        ans[i-len(stored)] = pair
    return ans
