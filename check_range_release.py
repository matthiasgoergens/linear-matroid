"""Check interval releases, persistent floors, and the one-pack error charge.

Slots are 0-based, and windows are half-open. This checks correctness by
direct scans and checks short-band tables against those scans.
"""
from collections import Counter, defaultdict
from random import Random
from slot_sweep import occupied as sweep_slots, cached_occupied


def optimum(jobs, keys):
    """Independent oracle. Try deleting slots in descending cost order.

    With jobs in deadline order, the earliest available legal slot is safe
    by exchange with its occupant in any feasible schedule.
    """
    slots = set(range(len(keys)))
    for x in sorted(slots, key=keys.__getitem__, reverse=True):
        available = slots - {x}
        for lo, hi in jobs:
            y = next((i for i in range(lo, hi) if i in available), None)
            if y is None:
                break
            available.remove(y)
        else:
            slots.remove(x)
    assert len(slots) == len(jobs)
    return slots


def reach(jobs, owner, j):
    """Alternating search, keeping paths even to slots we won't choose."""
    reached = {}
    queue = [j]
    for k in queue:
        for x in range(*jobs[k]):
            if x not in reached:
                reached[x] = k
                if x in owner:
                    queue.append(owner[x])
    assert set(reached) == set(range(min(reached), jobs[j][1]))
    return reached


def packs(cost, factor):
    """Use node (h,i) for dyadic block [i*2^h, (i+1)*2^h)."""
    levels = (len(cost)-1).bit_length()
    groups = {(0, x): [(x,)] for x in range(len(cost))}
    rep = [cost]
    cap = 1
    for h in range(1, levels+1):
        cap = max(cap, factor * (1 << h) // (h+1)**2)
        row = [None]*len(cost)
        for i in range(((len(cost)-1) >> h) + 1):
            children = [p for k in (2*i, 2*i+1) for p in groups.get((h-1, k), [])]
            out = []
            for p in sorted(children, key=lambda p: cost[p[-1]]):
                if not out or len(out[-1])+len(p) > cap:
                    out.append(p)
                else:
                    out[-1] += p
            groups[h, i] = out
            for p in out:
                assert cost[p[-1]] == max(cost[x] for x in p)
                for x in p:
                    row[x] = cost[p[-1]]
                    assert rep[-1][x] <= row[x]
        rep.append(row)
    return rep, groups


def canonical(lo, hi):
    h = 0
    while lo < hi:
        if lo % 2:
            yield h, lo
            lo += 1
        if hi % 2:
            hi -= 1
            yield h, hi
        lo //= 2
        hi //= 2
        h += 1


def band_minimum(lo, hi, raw, history, rep, width):
    """Stress short height bands. Only compare ranks within each catalogue."""
    height = len(rep)
    best = len(rep[0])
    for endpoint in {lo, hi-1}:
        assigned = {(h, i) for h, i in raw
                    if endpoint >> (h+1) == i >> 1}
        above = -1
        for a in reversed(range(0, height, width)):
            b = min(height, a+width)
            keys = {-1}
            for h in range(a, b):
                start = (endpoint >> (h+1)) << (h+1)
                keys.update(rep[h][start:start+(2 << h)])
            table = sorted(keys)
            order = {k: j for j, k in enumerate(table)}
            floor = 0
            local = len(table)
            for h in reversed(range(a, b)):
                p = endpoint >> h
                for i in (p, p ^ 1):
                    if (h, i) in assigned:
                        local = min(local, max(order[raw[h, i]], floor))
                floor = max(floor, order[history[h, p]])
            if local < len(table):
                best = min(best, max(above, table[local]))
            above = max(above, table[floor])
    return best


def check(cost, jobs, factor):
    jobs = sorted(jobs, key=lambda job: job[1])
    n = len(cost)
    stats = Counter(instances=1)
    rep, groups = packs(cost, factor)
    history = defaultdict(lambda: -1)
    peak = cost.copy()
    first = {}
    owner, taken = {}, {}
    for j in range(len(jobs)):
        path = reach(jobs, owner, j)
        blocks = list(canonical(min(path), jobs[j][1]))
        offers = {}
        level = {}
        raw = {}
        for h, i in blocks:
            floor = max((history[k, i >> (k-h)] for k in range(h+1, len(rep))),
                        default=-1)
            for x in range(i << h, (i+1) << h):
                level[x] = h
                if x not in owner:
                    raw[h, i] = min(raw.get((h, i), n), rep[h][x])
                    offers[x] = max(floor, rep[h][x])
                    assert offers[x] >= peak[x]
        assert path.keys() == level.keys()
        emission, x = min((e, y) for y, e in offers.items())
        assert emission == band_minimum(min(path), jobs[j][1], raw, history,
                                        rep, 1 + j % 4)
        if min(raw.values()) < emission:
            stats['binding floors'] += 1
        # Store each nonempty block's own raw minimum before flooring.
        for v, r in raw.items():
            history[v] = max(history[v], r)
        for y in offers:
            r = raw[level[y], y >> level[y]]
            if r > peak[y]:
                peak[y] = r
                first[y] = level[y]
        taken[x] = emission, j

        # Follow the alternating path backwards from the chosen slot.
        occupied = {k: y for y, k in owner.items()}
        while True:
            k = path[x]
            owner[x] = k
            if k == j:
                break
            stats['reassignments'] += 1
            x = occupied[k]
        assert owner.keys() == taken.keys()
        assert set(owner.values()) == set(range(j+1))
        assert all(jobs[k][0] <= y < jobs[k][1] for y, k in owner.items())

    synthetic = [taken.get(x, (peak[x], len(jobs))) for x in range(n)]
    assert optimum(jobs, synthetic) == set(owner)
    true = optimum(jobs, cost)
    assert sweep_slots(cost, jobs) == true
    assert cached_occupied(cost, jobs) == true
    raised = {x for x in range(n) if x not in owner and peak[x] > cost[x]}
    assert true - owner.keys() <= raised
    stats['misses'] = len(true - owner.keys())
    stats['raised'] = len(raised)
    charged = {}
    for x in raised:
        h = next(h for h in range(1, first[x]+1) if rep[h][x] >= peak[x])
        node = h, x >> h
        pack = next(p for p in groups[node] if x in p)
        assert rep[h-1][x] < peak[x] <= rep[h][x]
        assert charged.setdefault(node, (peak[x], pack)) == (peak[x], pack)
    stats['charged merges'] = len(charged)
    return stats


if __name__ == '__main__':
    for m in range(1, 24):
        windows = [(2*i+1, 6*m-i) for i in range(m)]
        cost = list(range(2*m+1, 8*m+1))
        for i, (lo, hi) in enumerate(windows):
            cost[lo], cost[hi-1] = 2*i+1, 2*i+2
        assert optimum(windows[::-1], cost) == {lo for lo, _ in windows}
        rounded = [(lo+1, hi) for lo, hi in windows[::-1]]
        assert optimum(rounded, cost) == {hi-1 for _, hi in windows}
    rng = Random(392058)
    counts = Counter()
    for _ in range(2000):
        n = rng.randint(2, 64)
        cost = rng.sample(range(n), n)
        jobs = []
        for x in rng.sample(range(n), rng.randint(1, n)):
            # Distinct witnesses x ensure feasibility. Bias some endpoints to
            # common deadlines so partial queries revisit earlier blocks.
            lo = rng.randint(0, x)
            hi = rng.choice([n, rng.randint(x+1, n)])
            jobs.append((lo, hi))
        counts.update(check(cost, jobs, rng.choice([1, 4, 8, 12])))
    assert counts['binding floors'] > 0 and counts['reassignments'] > 0
    assert counts['raised'] > counts['charged merges'] > 0 and counts['misses'] > 0
    print(dict(counts))
