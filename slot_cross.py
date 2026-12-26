"""Priced interval slots. See SLOT_CROSS.md. Default price oracles are for testing."""
from slot_layers import reference
from slot_sweep import cached_occupied


def ordering(n, jobs):
    ends = [[] for _ in range(n+1)]
    starts = [[] for _ in range(n)]
    for i, (a, b) in enumerate(jobs):
        if not 0 <= a < b <= n:
            raise ValueError("invalid window")
        ends[b].append(i)
    for bucket in reversed(ends):
        for i in bucket:
            starts[jobs[i][0]].append(i)
    return [i for bucket in starts for i in bucket]


def crossed(n, jobs, order):
    marked = [False]*len(jobs)
    for windows, ids in [(jobs, order), (rev := [(n-b, n-a) for a, b in jobs], ordering(n, rev))]:
        stack = []
        for i in ids:
            a, b = windows[i]
            while stack and windows[stack[-1]][1] <= a:
                stack.pop()
            while stack and windows[stack[-1]][1] < b:
                marked[stack.pop()] = True
            stack.append(i)
    return marked


def peel(jobs, ids, marked):
    free, rest = [], []
    end = -1
    for i in ids:
        a, b = jobs[i]
        if marked[i]:
            end = max(end, b)
        (rest if b <= end else free).append(i)
    outer, core = [], []
    last = limit = hi = -1
    for i in rest:
        a, b = jobs[i]
        if last != a:
            last, limit = a, hi
        hi = max(hi, b)
        (outer if b >= limit else core).append(i)
    return free, outer, core


def slow_tree(cost, jobs, ids, used):
    taken = set()
    for i in reversed(ids):
        a, b = jobs[i]
        x = min((x for x in range(a, b) if not used[x] and x not in taken),
                key=lambda x: (cost[x], x), default=None)
        if x is None:
            raise ValueError("infeasible")
        taken.add(x)
    return taken


def assign(n, jobs, ids, used):
    # Delete-only successor. Small bitmaps and explicit unions of empty runs.
    width = max(1, n.bit_length()//2)
    size = (n+width-1)//width
    masks = [0]*size
    for i, live in enumerate(used):
        if live:
            masks[i//width] |= 1 << (i%width)
    first = [0]*(1 << width)
    for i in range(2, len(first), 2):
        first[i] = 1+first[i//2]
    owner = list(range(size+1))
    lo, hi = owner.copy(), owner.copy()

    def merge(i):
        p, q = owner[i], owner[i+1]
        if hi[p]-lo[p] < hi[q]-lo[q]:
            p, q = q, p
        for v in range(lo[q], hi[q]+1):
            owner[v] = p
        lo[p], hi[p] = min(lo[p], lo[q]), max(hi[p], hi[q])

    for i, mask in enumerate(masks):
        if not mask:
            merge(i)
    ends = [[] for _ in range(n+1)]
    for j in ids:
        ends[jobs[j][1]].append(j)
    answer = [None]*len(jobs)
    for bucket in ends:
        for j in bucket:
            a, b = jobs[j]
            i, offset = divmod(a, width)
            mask = masks[i] & ~((1 << offset)-1)
            if not mask:
                i = hi[owner[i+1]]
                mask = masks[i]
            x = first[mask]
            answer[j] = i*width+x
            assert answer[j] < b
            masks[i] ^= 1 << x
            if not masks[i]:
                merge(i)
    return answer


def schedule(cost, jobs, choose=reference, tree=slow_tree, *, hybrid=True):
    jobs = list(jobs)
    n = len(cost)
    if len(jobs) > n:
        raise ValueError("infeasible")
    ids = order = ordering(n, jobs)
    layers = []
    while ids and (not hybrid or sum(jobs[i][1]-jobs[i][0] for i in ids) > (1+len(layers))*n):
        flags = crossed(n, [jobs[i] for i in ids], range(len(ids)))
        marked = [False]*len(jobs)
        for i, flag in zip(ids, flags):
            marked[i] = flag
        free, outer, ids = peel(jobs, ids, marked)
        layers.append((free, outer))
    used = [False]*n
    for i in cached_occupied(cost, [jobs[j] for j in ids]):
        used[i] = True
    starts, ends = [0]*n, [0]*(n+1)

    def include(batch):
        for j in batch:
            a, b = jobs[j]
            starts[a] += 1
            ends[b] += 1

    include(ids)
    for free, outer in reversed(layers):
        include(outer)
        if outer:
            def rows():
                low = high = 0
                for x in range(n):
                    low += ends[x+1]-used[x]
                    high += starts[x]-used[x]
                    yield None if used[x] else x, max(0, low), min(len(outer), high)
            for x in choose(cost, rows()):
                used[x] = True
        if free:
            for x in tree(cost, jobs, free, used):
                used[x] = True
            include(free)
    return assign(n, jobs, order, used)


def lean_tree(cost, jobs, ids, used):
    import subprocess
    lines = [f"{i} {p}\n" for i, p in enumerate(cost)]
    stack = []
    j = 0
    for x in range(len(cost)+1):
        while stack and stack[-1] == x:
            stack.pop()
            lines.append("close\n")
        while j < len(ids) and jobs[ids[j]][0] == x:
            stack.append(jobs[ids[j]][1])
            lines.append("open\n")
            j += 1
        if stack and not used[x]:
            lines.append(f"{x}\n")
    out = subprocess.run(['lake', 'env', 'lean', '-s', '65536', '--run', 'SlotTree.lean'],
                         input=''.join(lines), text=True, capture_output=True)
    if out.returncode:
        raise RuntimeError(out.stdout+out.stderr)
    if out.stdout.strip() == 'infeasible':
        raise ValueError("infeasible")
    return set(map(int, out.stdout.split()))
