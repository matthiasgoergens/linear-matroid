"""Priced unit slots via strict containment layers. See SLOT_LAYERS.md.

The default chain backend is a small-instance oracle. A linear quota
solver can be passed as choose(cost, rows), returning selected slot IDs.
"""
from slot_sweep import cached_occupied


def reference(cost, rows):
    # At each prefix accept the forced cheapest and discard the excess
    # dearest. Repeated scans are for testing the reduction only.
    chosen, live = set(), set()
    key = lambda x: (cost[x], x)
    for i, low, high in rows:
        if i is not None:
            live.add(i)
        if low > high or len(chosen) > high or len(chosen)+len(live) < low:
            raise ValueError("infeasible")
        while len(chosen)+len(live) > high:
            live.remove(max(live, key=key))
        while len(chosen) < low:
            x = min(live, key=key)
            live.remove(x)
            chosen.add(x)
    assert not live
    return chosen


def schedule(cost, jobs, choose=reference, *, hybrid=True):
    """Return one optimal slot per job, in input order."""
    n = len(cost)
    jobs = list(jobs)
    m = len(jobs)
    if m > n:
        raise ValueError("infeasible")
    starts = [[] for _ in range(n)]
    ends = [[] for _ in range(n+1)]
    for j, (l, r) in enumerate(jobs):
        if not 0 <= l < r <= n:
            raise ValueError("invalid window")
        ends[r].append(j)
    # Stable counting sorts, including the tie-break on release.
    for bucket in ends:
        for j in bucket:
            starts[jobs[j][0]].append(j)
    ends = [[] for _ in range(n+1)]
    for bucket in starts:
        for j in bucket:
            ends[jobs[j][1]].append(j)

    by_layer = [None]*m
    layers = []
    volume = sum(r-l for l, r in jobs)
    while volume > ((len(layers)+1)*n if hybrid else 0):
        limit = -1
        layer = []
        for bucket in starts:
            for j in bucket:
                if by_layer[j] is None and jobs[j][1] >= limit:
                    layer.append(j)
            for j in bucket:
                if by_layer[j] is None:
                    limit = max(limit, jobs[j][1])
        for j in layer:
            by_layer[j] = len(layers)
            l, r = jobs[j]
            volume -= r-l
        layers.append(layer)

    core = [job for j, job in enumerate(jobs) if by_layer[j] is None]
    releases, deadlines = [0]*n, [0]*(n+1)
    used = [False]*n
    for i in cached_occupied(cost, core):
        used[i] = True
    for l, r in core:
        releases[l] += 1
        deadlines[r] += 1

    for layer in reversed(layers):
        for j in layer:
            l, r = jobs[j]
            releases[l] += 1
            deadlines[r] += 1

        def rows():
            lower = upper = 0
            for i in range(n):
                upper += releases[i] - used[i]
                lower += deadlines[i+1] - used[i]
                yield None if used[i] else i, max(0, lower), min(len(layer), upper)

        added = choose(cost, rows())
        assert len(added) == len(layer)
        for i in added:
            used[i] = True

    # Earliest free chosen slot, with a monotone cursor per peeled layer.
    cursor = [0]*len(layers)
    answer = [None]*m
    for bucket in ends:
        for j in bucket:
            l, r = jobs[j]
            k = by_layer[j]
            i = l if k is None else max(l, cursor[k])
            while i < r and not used[i]:
                i += 1
            assert i < r
            used[i] = False
            answer[j] = i
            if k is not None:
                cursor[k] = i+1
    return answer


def lean_choose(cost, rows):
    """Use SlotBackend.lean from the repo root with integer prices."""
    import subprocess
    data = ''.join(f'{-1 if i is None else i} {0 if i is None else cost[i]} {lo} {hi}\n'
                   for i, lo, hi in rows)
    out = subprocess.run(['lake', 'env', 'lean', '-s', '65536', '--run', 'SlotBackend.lean'],
                         input=data, text=True, capture_output=True)
    if out.returncode:
        raise RuntimeError(out.stdout+out.stderr)
    if out.stdout.strip() == 'infeasible':
        raise ValueError("infeasible")
    return set(map(int, out.stdout.split()))
