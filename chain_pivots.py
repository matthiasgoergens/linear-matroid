"""Deterministic comparison algorithm for equal-increment colours.

pred[x] contains ALL strict predecessors. rank accepts frozensets and
cheaper(x,y) is the sole oracle for a strict total order. The comparison
analysis uses a linear selection primitive. This version uses groups
of five. No bound on unweighted work is intended.
"""
from collections import defaultdict


def dilworth(items, pred):
    """Maximum antichain and minimum chain partition by bipartite matching."""
    adj = {x: sorted(pred[x] & items) for x in items}
    prev = {}

    def augment(x, seen):
        for y in adj[x]:
            if y in seen:
                continue
            seen.add(y)
            if y not in prev or augment(prev[y], seen):
                prev[y] = x
                return True
        return False

    for x in sorted(items):
        augment(x, set())
    paths = []
    for x in sorted(items-set(prev.values())):
        path = [x]
        while path[-1] in prev:
            path.append(prev[path[-1]])
        paths.append(path)
    left = {path[0] for path in paths}
    todo, right = list(left), set()
    while todo:
        for y in adj[todo.pop()]:
            right.add(y)
            if prev[y] not in left:
                left.add(prev[y])
                todo.append(prev[y])
    antichain = left-right
    assert len(antichain) == len(paths)
    assert all(not pred[x] & antichain for x in antichain)
    assert sum(map(len, paths)) == len(items)
    return antichain, paths


def layers(active, pred, color, bits=1):
    remaining = defaultdict(set)
    for x in sorted(active):
        remaining[color[x]].add(x)
    best = {i: dilworth(s, pred)[0] for i, s in remaining.items()}
    layer = defaultdict(set)
    packet = {}
    while best:
        i = max(best, key=lambda c: len(best[c]))
        a = best.pop(i)
        layer[(len(a).bit_length()-1)//bits].update(a)
        for x in a:
            packet[x] = a
        remaining[i] -= a
        if remaining[i]:
            best[i] = dilworth(remaining[i], pred)[0]
    return layer, packet


def least(items, k, cheaper):
    """Return the k cheapest as a set."""
    if not k or k == len(items):
        return set(items) if k else set()

    def median(group):
        out = []
        for x in group:
            i = len(out)
            while i and cheaper(x, out[i-1]):
                i -= 1
            out.insert(i, x)
        return out[len(out)//2]

    def select(a, i):
        if len(a) <= 5:
            pivot = median(a)
        else:
            mids = [median(a[j:j+5]) for j in range(0, len(a), 5)]
            pivot = select(mids, len(mids)//2)
        lower = [x for x in a if x != pivot and cheaper(x, pivot)]
        if len(lower) == i:
            return pivot
        if len(lower) > i:
            return select(lower, i)
        rest = set(a).difference(lower, {pivot})
        return select(list(rest), i-len(lower)-1)

    pivot = select(list(items), k)
    return {x for x in items if x != pivot and cheaper(x, pivot)}


def positions(a, b, bits, cheaper):
    """Number of members of sorted a preceding each member of disjoint sorted b."""
    stride = 1 << bits
    out = []
    low = 0
    for y in b:
        while low+stride <= len(a) and cheaper(a[low+stride-1], y):
            low += stride
        l, r = low, min(low+stride-1, len(a))
        while l < r:
            mid = (l+r)//2
            if cheaper(a[mid], y):
                l = mid+1
            else:
                r = mid
        out.append(l)
    return out


def merge_chains(chains, cheaper):
    while len(chains) > 1:
        merged = []
        for i in range(0, len(chains)-1, 2):
            a, b = chains[i:i+2]
            c, low = [], 0
            for y, high in zip(b, positions(a, b, 0, cheaper)):
                c.extend(a[low:high])
                c.append(y)
                low = high
            merged.append(c+a[low:])
        if len(chains)%2:
            merged.append(chains[-1])
        chains = merged
    return chains[0]


def solve(pred, color, rank, cheaper, trace=None):
    active, winners = set(pred), set()
    q = len({color[x] for x in active})
    bits = max(1, (q-1).bit_length())
    budget = 1 << (2*bits)
    while active:
        layer, packet = layers(active, pred, color, bits)
        chains = {i: dilworth(s, pred)[1] for i, s in layer.items()}
        j = max(layer, key=lambda i: len(layer[i]) << i)
        m = len(layer[j])
        unhit = set(layer[j])
        middle = set()
        while unhit:
            group = packet[next(iter(unhit))]
            k = len(group)//4
            middle.update(least(group, len(group)-k, cheaper) - least(group, k, cheaper))
            unhit -= group
        runs = []
        hits = 0
        while middle and len(runs) < budget:
            run = max(([x for x in path if x in middle] for path in chains[j]),
                      key=lambda xs: sum(len(packet[x]) for x in xs))
            runs.append(run)
            for x in run:
                hits += len(packet[x])
                middle -= packet[x]
        pivots = merge_chains(runs, cheaper)
        assert 3*hits >= m and len(pivots) << (bits*j) <= m
        before = {x: set(pivots[:l]) for l, x in enumerate(pivots)}
        for i, paths in chains.items():
            for path in paths:
                a = [x for x in path if x not in before]
                if i < j-2:
                    for x, k in zip(pivots, positions(a, pivots, 2*(j-i), cheaper)):
                        before[x].update(a[:k])
                else:
                    d = max(i-j, 0)
                    cuts = positions(pivots, a, bits*(d+2)+d, cheaper)
                    for y, k in zip(a, cuts):
                        for x in pivots[k:]:
                            before[x].add(y)
        yes, no = set(), set()
        for x, earlier in before.items():
            base = frozenset(winners | earlier)
            if rank(base | {x}) > rank(base):
                yes.update(packet[x] & earlier)
                yes.add(x)
            else:
                no.update(packet[x]-earlier)
        assert 12*(len(yes)+len(no)) >= m and not yes & no
        if trace is not None:
            trace(active, j, m, before, yes, no, set(layer))
        winners |= yes
        active -= yes | no
    return winners
