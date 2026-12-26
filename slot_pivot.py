"""Priced slots with a common cut and ordered nested families. See SLOT_PIVOT.md."""
import slot_cross


def schedule(cost, jobs, **backends):
    n = len(cost)
    jobs = list(jobs)
    m = len(jobs)
    if not m:
        return []
    if m > n:
        raise ValueError("infeasible")
    ids = slot_cross.ordering(n, jobs)
    cut = jobs[ids[-1]][0]
    if min(b for a, b in jobs) < cut:
        raise ValueError("no common cut")
    # Reverse deadline ties at each release to obtain increasing (a,b).
    ends = [[] for _ in range(n+1)]
    for j in range(m):
        ends[jobs[j][1]].append(j)
    starts = [[] for _ in range(n)]
    for bucket in ends:
        for j in bucket:
            starts[jobs[j][0]].append(j)
    ordered = [jobs[j] for bucket in starts for j in bucket]
    deadlines = [b for b, bucket in enumerate(ends) for _ in bucket]
    relaxed = [(job[0], b) for job, b in zip(ordered, deadlines)]
    slots = slot_cross.schedule(cost, relaxed, hybrid=False, **backends)
    q = sum(x < cut for x in slots)
    # At a boundary the first i original deadlines as a multiset
    # equal the first i sorted deadlines.
    suffix = [n]*(m+1)
    for i in reversed(range(m)):
        suffix[i] = min(ordered[i][1], suffix[i+1])
    lo, hi, last = 0, m, 0
    for i, (_, b) in enumerate(ordered, 1):
        last = max(last, b)
        if i == m or last <= suffix[i]:
            if i <= q:
                lo = i
            if i >= q:
                hi = i
                break
    if q and lo < q < hi:
        relaxed[lo:hi] = ordered[lo:hi]
        slots = slot_cross.schedule(cost, relaxed, hybrid=False, **backends)
    used = [False]*n
    for x in slots:
        used[x] = True
    return slot_cross.assign(n, jobs, ids, used)
