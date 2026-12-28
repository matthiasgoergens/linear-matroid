"""Local tests for HIDDEN_CUBE.md. No need to construct the enormous
tree for all scales at once. Slots are checked by augmenting paths."""
from math import comb
from random import Random

rng = Random(90426)


def trial(h, spacing, parity=False):
    q = h//2
    j = h*spacing + rng.randrange(h*spacing)
    H = j+2
    # Only sample the h-dimensional embedded cube. Include a background
    # source at every leaf to delay completion of entire prefixes.
    splits = [i*spacing for i in range(h)]
    mask = rng.randrange(1 << H)
    leaf = [mask ^ sum(((v >> (h-1-i)) & 1) << (H-1-k)
                       for i,k in enumerate(splits)) for v in range(1 << h)]
    labels = [(v, role, a) for v in range(1 << h) for role in (0, 1) for a in range(q)]
    sources = [(u, -1, 0) for u in range(1 << H)] + [x for x in labels if x[1] == 0]
    rng.shuffle(sources)
    if parity:
        def priority(x):
            k = x[0] if x[1] == -1 else leaf[x[0]]
            return sum(((k ^ mask) >> (H-1-i)) & 1 for i in splits) % 2
        sources.sort(key=priority)
    time = {}
    for r, (v, role, a) in enumerate(sources):
        u = v if role == -1 else leaf[v]
        for d in range(H+1):
            time[d, u >> (H-d)] = r

    def done(v, d):
        return time[d, leaf[v] >> (H-d)]

    times = {x: r for r,x in enumerate(sources) if x[1] == 0}
    for x in labels:
        if x[1] == 1:
            times[x] = done(x[0], j) + rng.random()
    order = sorted(labels, key=times.get)
    dfs = sorted(labels, key=lambda x:
                 tuple(done(x[0], k+spacing) for k in splits) + (x[1], x[2]))
    ref = {x: i for i,x in enumerate(dfs)}
    matched = {}

    def augment(v, seen):
        for i in range(h):
            w = v ^ (1 << i)
            slot = min(v,w), max(v,w)
            if slot not in seen:
                seen.add(slot)
                if slot not in matched or augment(matched[slot], seen):
                    matched[slot] = v
                    return True
        return False

    def wins(seq):
        matched.clear()
        return sum(x[1] for x in seq if augment(x[0], set()))

    m = wins(order)
    baseline = wins(dfs)
    assert baseline*4 == h*comb(h, h//2)
    if parity:
        assert m == h*(1 << (h-2))
    # Maximum bipartite matching between targets and crossed sources.
    adj = {}
    for x in order:
        if not x[1]:
            continue
        v = x[0]
        adj[x] = []
        for y in order:
            if y[1] or times[x] > times[y] or ref[x] < ref[y]:
                continue
            w = y[0]
            k = splits[h-(v^w).bit_length()]
            assert done(v, min(k+2*h*spacing,H)) < done(w,H) <= done(v,k+spacing)
            adj[x].append(y)
    match = {}

    def cross(x, seen):
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                if y not in match or cross(match[y], seen):
                    match[y] = x
                    return True
        return False
    for x in adj:
        cross(x, set())
    assert m <= baseline + len(match)
    return m > baseline


def packed(h, H, t, phase):
    """Small full construction. Track every source and every target.
    Use the cube slot matching separately in each direct summand."""
    q = h//2
    p = 2*h*t
    n = 1 << H
    starts = list(range(phase, H-p+1, p))
    active = {j: a for a in starts for j in range(a+p//2, a+p)}
    flips = [rng.getrandbits(1) for _ in range(n)]
    def image(u):
        v = 0
        for k in range(H-1, -1, -1):
            v = 2*v + (((u >> k) & 1) ^ flips[(n+u) >> (k+1)])
        return v
    leaves = [image(u) for u in range(n)]
    assert sorted(leaves) == list(range(n))

    def address(u, a):
        return sum(((u >> (H-1-a-k*t)) & 1) << k for k in range(h))

    def benchmark(u):
        key = [u >> (H-phase)]
        for a in starts:
            key.extend((address(u, a).bit_count() % 2, u >> (H-a-p)))
        return key + [u]

    # Stage the source batches in benchmark order. Process matching
    # target batches after the last source sharing their depth-j prefix.
    events = {}
    for u in range(n):
        for j in range(H):
            events.setdefault((j, leaves[u] >> (H-j)), []).append(u)
    remaining = {x: len(v) for x,v in events.items()}
    matches = {}
    def attempt(j, u):
        if j not in active:
            # Private parallel pairs, each processed source first.
            return 0
        a = active[j]
        key = (j, u & ~sum(1 << (H-1-a-k*t) for k in range(h)))
        match = matches.setdefault(key, {})
        def insert(v, seen):
            for k in range(h):
                w = v ^ (1 << k)
                slot = min(v, w), max(v, w)
                if slot in seen:
                    continue
                seen.add(slot)
                if slot not in match or insert(match[slot], seen):
                    match[slot] = v
                    return True
            return False
        return sum(insert(address(u, a), set()) for _ in range(q))

    wins = [0]*H
    for u in sorted(range(n), key=benchmark):
        for j in range(H):
            attempt(j, u)
        for j in reversed(range(H)):
            key = (j, leaves[u] >> (H-j))
            remaining[key] -= 1
            if remaining[key] == 0:
                rng.shuffle(events[key])
                for v in events[key]:
                    wins[j] += attempt(j, v)
    assert not any(remaining.values())
    assert len(matches) == len(active)*n//(1<<h)
    assert wins == [q*n//2 if j in active else 0 for j in range(H)]
    print('packed', (h,H,t,phase), 'wins by layer', wins)


if __name__ == '__main__':
    improved = 0
    for h,t in [(2,1),(2,2),(4,1),(6,1)]:
        for i in range(60):
            improved += trial(h,t,i%10 == 0)
    assert improved
    print('240 local scans passed;', improved, 'above DFS')
    packed(2, 9, 1, 1)
    packed(2, 10, 2, 2)
    packed(4, 9, 1, 0)
