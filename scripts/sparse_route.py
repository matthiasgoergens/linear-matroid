"""Longest prefix in a k-row span, over a prime field. Row 0 is zero.
Dates split exactly one prefix class in two. Only batch extrema see order.
"""
from table_route import build


def sparse(rows, targets, columns, k, least, greatest, rng, p):
    data = dict(enumerate(rows))
    ids = list(data)
    tree, _ = build(data, ids, columns, least, greatest, rng)
    edge = {j: (a, b) for a, b, j in tree}
    assert len(edge) == len(columns) == len(ids)-1

    def failures(keys, jobs):
        tests = {}
        for i, (t, terms) in enumerate(jobs):
            diff = {j for j in keys if
                    (t[j]-sum(f*rows[x][j] for x, f in terms)) % p}
            if diff:
                tests[i] = diff
        ans = [None]*len(jobs)
        for i, d in zip(tests, least(list(tests.values())), strict=True):
            ans[i] = d
        return ans

    def fixed(vertices, split, tasks, h):
        if not tasks:
            return []
        if len(vertices) == 1 or not h:
            return [tuple((vertices[0], f) for f in fs) for _, fs in tasks]
        keys = set(split)
        divisor = 2 if h <= 5 else (h+1)**2
        sample = [0]+rng.sample(vertices[1:], (len(vertices)-1)//divisor)
        small, nearest = build(data, sample, keys, least, greatest, rng)
        sub = {j: (a, b) for a, b, j in small}
        rest = list(set(vertices)-set(sample))
        anchor = nearest(rest)
        departures = least([{j for j in keys if rows[x][j] != rows[anchor[x]][j]}
                            for x in rest])
        blocks, missing = {}, {}
        for x, j in zip(rest, departures, strict=True):
            blocks.setdefault(j, []).append(x)
            missing[x] = blocks[j]
        ans = fixed(sample, sub, tasks, h)
        at = failures(keys, [(t, a) for (t, _), a in zip(tasks, ans, strict=True)])
        trials, tags = [], []
        for i, j in enumerate(at):
            if j is None or j in sub:
                continue
            block = blocks[j] if j in blocks else missing[split[j][0]]
            t, fs = tasks[i]
            for x in block:
                for b, f in enumerate(fs):
                    trials.append(({d: (t[d]-f*rows[x][d]) % p for d in keys},
                                   fs[:b]+fs[b+1:]))
                    tags.append((i, x, f))
        tail = fixed(vertices, split, trials, h-1)
        choices = [(i, a+((x, f),)) for (i, x, f), a in zip(tags, tail, strict=True)]
        scores = failures(keys, [(tasks[i][0], a) for i, a in choices])
        buckets = [{d: a} for d, a in zip(at, ans, strict=True)]
        for (i, a), d in zip(choices, scores, strict=True):
            buckets[i][d] = a
        live = [i for i, b in enumerate(buckets) if None not in b]
        best = dict(zip(live, greatest([set(buckets[i]) for i in live]), strict=True))
        return [b[best.get(i)] for i, b in enumerate(buckets)]

    ans = [() for _ in targets]
    for h in range(1, k+1):
        at = failures(columns, list(zip(targets, ans, strict=True)))
        tests = {}
        for i, j in enumerate(at):
            if j is not None:
                u, _ = edge[j]
                pool = [0, u]+[x for x, _ in ans[i]]
                for x in pool:
                    for y in pool:
                        tests[i, x, y] = {j} | {c for c in columns if rows[x][c] != rows[y][c]}
        first = dict(zip(tests, least(list(tests.values())), strict=True))
        jobs, tasks = [], []
        for i, j in enumerate(at):
            if j is None:
                continue
            u, v = edge[j]
            def same(x, y):
                return first[i, x, y] == j
            # Group old terms before j, then divide the splitting total.
            totals = {}
            for x, f in ans[i]:
                a = next((y for y in [0, u, *totals] if same(x, y)), x)
                totals[a] = (totals.get(a, 0)+f) % p
            totals.pop(0, None)
            mass = totals.pop(u, 0)
            delta = targets[i][j]-sum(rows[x][j]*f for x, f in totals.items())
            if same(0, u):
                z = u if rows[u][j] else v
                totals[z] = delta*pow(rows[z][j], -1, p) % p
            else:
                totals[u] = (delta-mass*rows[v][j])*pow(rows[u][j]-rows[v][j], -1, p) % p
                totals[v] = (mass-totals[u]) % p
            fs = tuple(f for f in totals.values() if f)
            assert h <= len(fs) <= h+1
            if len(fs) == h:
                jobs.append(i)
                tasks.append((targets[i], fs))
        for i, a in zip(jobs, fixed(ids, edge, tasks, h), strict=True):
            ans[i] = a
    return ans
