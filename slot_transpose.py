"""Linear reduction when the job sets seen by slots are laminar."""
from slot_cross import assign, ordering, slow_tree


class NotLaminar(Exception):
    pass


def quotas(n, jobs, order):
    # Coordinates within each component put the left and right extremes
    # next to one another. Emit (lo, hi, capacity) in those coordinates.
    starts, ends = [[] for _ in range(n)], [[] for _ in range(n+1)]
    for a, b in jobs:
        starts[a].append(b)
        ends[b].append(a)
    perm, rows = [], []
    i = 0
    while i < len(order):
        lo, hi = jobs[order[i]]
        pivot = lo
        j = i+1
        while j < len(order) and jobs[order[j]][0] < hi:
            pivot, b = jobs[order[j]]
            hi = max(hi, b)
            j += 1
        if any(jobs[order[k]][1] <= pivot for k in range(i, j)):
            raise NotLaminar
        i = j
        mid = len(perm) + pivot-lo
        perm.extend(range(pivot-1, lo-1, -1))
        perm.extend(range(hi-1, pivot-1, -1))

        # Right chain in increasing inclusion order.
        right = []
        size, last = 0, -1
        for t in range(hi-1, pivot-1, -1):
            for a in ends[t+1]:
                size += 1
                last = max(last, a)
            right.append((t, last, size))

        size, first, last = 0, hi, -1
        subset = 0
        left = []
        for t in range(lo, pivot):
            for b in starts[t]:
                size += 1
                first, last = min(first, b), max(last, b)
            while subset < len(right) and right[subset][1] <= t:
                subset += 1
            disjoint = hi-last
            contains = hi-first
            if max(subset, disjoint) < contains:
                raise NotLaminar
            left.append(first)
            if t+1 == pivot or starts[t+1]:
                rows.append((mid-len(left), mid+subset, size))
        subset = 0
        for k, (t, _, size) in enumerate(right, 1):
            # All left jobs must end after t. Use the running MINIMUM.
            while subset < len(left) and left[subset] > t:
                subset += 1
            if t == pivot or ends[t]:
                rows.append((mid-subset, mid+k, size))
    return perm, rows


def schedule(cost, jobs, tree=slow_tree):
    n = len(cost)
    jobs = list(jobs)
    ids = ordering(n, jobs)
    perm, rows = quotas(n, jobs, ids)
    # How many new rejections does each quota force?
    windows = [(a,b) for a,b,_ in rows]
    stack, reject = [], []
    for i in reversed(ordering(len(perm), windows)):
        a,b,q = rows[i]
        old = 0
        while stack and stack[-1][0] < b:
            old += stack.pop()[1]
        total = max(old, b-a-q)
        reject.extend([(a,b)]*(total-old))
        stack.append((a,total))
    if len(perm)-len(reject) != len(jobs):
        raise ValueError("infeasible")
    # Reverse price comparison. Ties may be broken either way.
    bad = tree([-cost[x] for x in perm], reject, ordering(len(perm), reject),
               [False]*len(perm))
    chosen = [False]*n
    for x in perm:
        chosen[x] = True
    for i in bad:
        chosen[perm[i]] = False
    return assign(n, jobs, ids, chosen)
