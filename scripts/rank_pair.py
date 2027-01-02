"""Rank-oracle pair search. Dates are basis labels, in hidden order
from least to most important for greedy. Endpoints include a loop
(root). The parallel partition splits once at each date.
"""
from itertools import combinations
from table_route import build


def support(rank, basis, x):
    return {a for a in basis if rank((basis - {a}) | {x}) == len(basis)}


def table(rank, dates, vertices, least):
    """Symbols for the original class partitions, no field needed."""
    supp = {x: support(rank, dates, x) for x in vertices}
    active = [x for x in vertices if supp[x]]
    born = dict(zip(active, least([supp[x] for x in active]), strict=True))
    def symbol(x, j):
        if j not in supp[x]:
            return None
        w = born[x]
        if j == w:
            return (w, None)
        base = dates - {j, w}
        return w, frozenset(b for b in active if born[b] == w and
                            rank(base | {x, b}) < len(dates))
    return {x: {j: symbol(x, j) for j in dates} for x in vertices}


def misses(rank, dates, jobs, least):
    """First failure date of each proposed set of at most two endpoints."""
    bases = [dates.copy() for _ in jobs]
    for step in range(2):
        tests = {}
        for i, (_, pair) in enumerate(jobs):
            if step < len(pair):
                z = pair[step]
                if z not in bases[i]:
                    tests[i] = support(rank, bases[i], z) - set(pair[:step])
        for i, a in zip(tests, least(list(tests.values())), strict=True):
            bases[i].remove(a)
            bases[i].add(jobs[i][1][step])
    tests = {i: support(rank, b, x) - set(pair)
             for i, (b, (x, pair)) in enumerate(zip(bases, jobs, strict=True))}
    live = [i for i in tests if tests[i]]
    out = [None]*len(jobs)
    for i, a in zip(live, least([tests[i] for i in live]), strict=True):
        out[i] = a
    return out


def masks(rank, dates, ids, rows, edge, jobs, least):
    """Per-query candidate disagreement masks. jobs contain (target, fixed)."""
    root = ids[0]
    bases = []
    rem = {i: support(rank, dates, z) for i, (_, z) in enumerate(jobs) if z != root}
    at = dict(zip(rem, least(list(rem.values())), strict=True))
    for i in range(len(jobs)):
        bases.append(dates - {at.get(i)})
    def contracted(z):
        return lambda s: rank(s | {z}) - int(z != root)
    xs = [support(contracted(z), b, x) for b, (x, z) in zip(bases, jobs, strict=True)]
    live = [i for i, s in enumerate(xs) if s]
    born = dict(zip(live, least([xs[i] for i in live]), strict=True))
    test = [i for i in live if i in at]
    mark = {i for i, a in zip(test, least([{at[i], born[i]} for i in test]), strict=True)
            if a == at[i]}
    result = []
    for i, (x, z) in enumerate(jobs):
        local = {b: set() for b in ids}
        result.append(local)
        if i not in born:
            continue
        w, base = born[i], bases[i]
        rk = contracted(z)
        for b in ids:
            s = support(rk, base, b)
            if w not in s:
                local[b] = s | {w}
            else:
                local[b] = {j for j in base - {w}
                            if rk((base - {w, j}) | {x, b}) == len(base)}
            if i in mark:
                a = at[i]
                if rows[b][a] != rows[edge[w][0]][a]:
                    local[b].add(a)
    return result


def layer(rows, ids, keys, least, greatest, rng):
    """Use only the current dates. Sample includes the root."""
    sample = [ids[0]] + rng.sample(ids[1:], (len(ids)-1)//2)
    small, nearest = build(rows, sample, keys, least, greatest, rng)
    sub = {c: (a,b) for a,b,c in small}
    rest = list(set(ids) - set(sample))
    anchors = nearest(rest)
    dep = least([{j for j in keys if rows[x][j] != rows[anchors[x]][j]} for x in rest])
    child, missing = {}, {}
    for x, j in zip(rest, dep, strict=True):
        child.setdefault(j, []).append(x)
        missing[x] = child[j]
    return sample, sub, child, missing


def route(rows, ids, keys, queries, least, greatest, rng):
    if len(ids) == 1:
        return [ids[0]] * len(queries)
    sample, sub, child, _ = layer(rows, ids, keys, least, greatest, rng)
    ans = route(rows, sample, set(sub), queries, least, greatest, rng)
    pairs = [p for block in child.values() for p in combinations(block, 2)]
    def diff(x, y):
        return {c for c in keys if rows[x][c] != rows[y][c]}
    first = dict(zip(pairs, least([diff(x,y) for x,y in pairs]), strict=True))
    bad = {i: q[a] & child.keys() for i, (q,a) in enumerate(zip(queries, ans, strict=True))}
    live = [i for i in bad if bad[i]]
    trials = dict(zip(live, least([bad[i] for i in live]), strict=True))
    tests = [diff(ans[i], child[j][0]) | {j} for i,j in trials.items()]
    for (i,j), at in zip(trials.items(), least(tests), strict=True):
        group = child[j]
        if at != j or j in queries[i][group[0]]:
            continue
        a = group[0]
        for b in group[1:]:
            if first[a,b] not in queries[i][b]:
                a = b
        ans[i] = a
    return ans


def solve(rank, dates, ids, targets, least, greatest, rng):
    """ids[0] is a loop. Other ids and dates are two bases, possibly overlapping."""
    rows = table(rank, dates, ids, least)
    tree, _ = build(rows, ids, dates, least, greatest, rng)
    edge = {j: (a,b) for a,b,j in tree}
    assert set(edge) == dates
    root = ids[0]
    def job(i, a, b):
        return targets[i], tuple({a,b} - {root})

    def rec(rk, vertices, split):
        if len(vertices) == 1:
            return [(root,root)]*len(targets)
        keys = set(split)
        sample, sub, child, missing = layer(rows, vertices, keys, least, greatest, rng)
        omit = keys - set(sub)
        ans = rec(lambda s: rk(s | omit) - len(omit), sample, sub)
        at = misses(rk, keys, [job(i,*ab) for i,ab in enumerate(ans)], least)
        options = []
        for i, j in enumerate(at):
            if j is None or j in sub:
                continue
            pool = {root, *split[j], *ans[i]}
            options.extend((i, job(i,a,b)) for a,b in combinations(pool,2))
        score = misses(rk, keys, [t for _,t in options], least)
        cmp = least([{at[i], d} for (i,_),d in zip(options,score,strict=True) if d is not None])
        it = iter(cmp)
        improve = {i for (i,_),d in zip(options,score,strict=True)
                   if d is None or (next(it) == at[i] and d != at[i])}
        trials = []
        for i in improve:
            j = at[i]
            block = child[j] if j in child else missing[split[j][0]]
            trials.extend((i,z) for z in block)
        if not trials:
            return ans
        bad = masks(rk, keys, vertices, rows, split,
                    [(targets[i],z) for i,z in trials], least)
        mates = route(rows, vertices, keys, bad, least, greatest, rng)
        jobs = [job(i,z,b) for (i,z),b in zip(trials,mates,strict=True)]
        scores = misses(rk, keys, jobs, least)
        buckets = {i: {} for i in improve}
        for (i,z),b,d in zip(trials,mates,scores,strict=True):
            buckets[i][d] = z,b
        live = [i for i in improve if None not in buckets[i]]
        winners = dict(zip(live, greatest([set(buckets[i]) for i in live]), strict=True))
        for i in improve:
            ans[i] = buckets[i][winners.get(i)]
        return ans

    return rec(rank, ids, edge)
