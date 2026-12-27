"""Exhaustive geometry checks for SWING_CUT.md and SWING_BRIDGE.md."""


def check_geometry(pred, rank, members, ideals, orders, switches):
    # Fixture labels are bits, in a public topological order.
    full = len(rank) - 1
    masks = range(full + 1)
    size = max(t.bit_count() for t in switches)
    succ = {x: sum(y for y in members[full] if x & pred[y]) for x in members[full]}

    def layers(u):
        while u:
            layer = sum(x for x in members[u] if not u & pred[x])
            yield layer
            u ^= layer

    height = [len(list(layers(u))) for u in masks]
    for a in ideals:
        for b in ideals:
            assert rank[a]+rank[b]-rank[a | b]-rank[a & b] <= size*height[a & ~b]

    # For each cut try every exceptional set separating the two sides.
    for a in masks:
        b = full ^ a
        conn = rank[a]+rank[b]-rank[full]
        for z in masks:
            if any((pred[x] | succ[x]) & b & ~z for x in members[a & ~z]):
                continue
            assert conn <= size*height[a & ~z] + 3*z.bit_count()

    for c in masks:
        if not c or height[c] != c.bit_count():
            continue
        h = height[full ^ c]
        windows = []
        for x in members[full ^ c]:
            left, right = pred[x] & c, succ[x] & c
            if left and right:
                windows.append((min(members[right]), max(members[left])))
        pivots = []
        for hi, lo in sorted(windows):
            if not pivots or pivots[-1] < lo:
                pivots.append(hi)
        assert len(pivots) <= h
        seen = set()
        for _, before, _ in orders:
            base = 0
            for stop in pivots + [0]:
                end = before[stop] if stop else full
                if (base, end) not in seen:
                    seen.add((base, end))
                    gap = end ^ base
                    middle = c & gap
                    outside = gap ^ middle
                    early = sum(x for x in members[outside] if not pred[x] & middle)
                    late = outside ^ early
                    assert all(not succ[x] & middle for x in members[late])
                    u = base
                    won = 0
                    for layer in [*layers(early), middle, *layers(late)]:
                        for x in members[layer]:
                            assert not pred[x] & ~u
                            if rank[u | x] > rank[u]:
                                won |= x
                            u |= x
                    assert u == end
                    for v in ideals:
                        if base & ~v or v & ~end:
                            continue
                        deficit = rank[v]-rank[base]-(won & v).bit_count()
                        assert 0 <= deficit <= 3*h*size
                base = end | stop
