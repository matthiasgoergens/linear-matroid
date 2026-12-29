"""Exhaustive small grouped-rank merge and sampled jump checks.

Keys and occurrences use separate bit spaces. We build ordered slice ranks
directly from binary columns, then choose a reference basis independently
of the tested order. Covers are computed on improving crossing exchanges.
"""
from collections import Counter
from functools import cache
from itertools import permutations, product
from random import Random

from check_future_trees import bits, rank, subsets as nonempty


def subsets(mask):
    yield 0
    yield from nonempty(mask)


def greedy(f, order, contracted=0):
    s = contracted
    result = {}
    for x in order:
        result[x] = f[s | x] - f[s]
        s |= x
    return result


def heights(f, full):
    """Longest chain of strict marginal drops for each key."""
    ans = {}
    for x in bits(full):
        @cache
        def longest(s):
            v = f[s | x] - f[s]
            return max((longest(s | y) + (f[s | x | y] - f[s | y] < v)
                        for y in bits(full ^ s ^ x)), default=0)
        ans[x] = longest(0)
    return ans


def dependencies(f, w, contracted, answer):
    req = {x: w for x in bits(w)}
    for s in subsets(w):
        if f[s | contracted] - f[contracted] == sum(answer[x] for x in bits(s)):
            for x in bits(s):
                req[x] &= s
    return req


def check_packets(f, w, k, order, plus, minus, stats):
    """Reconstruct a possibly very different order without moving active keys."""
    req = dependencies(f, w, 0, plus)
    low = dependencies(f, w, k, minus)
    frozen = sum(x for x in bits(w) if plus[x] == minus[x])
    active = (k | w) ^ frozen
    remaining = frozen
    new = []
    for x in [y for y in order if y & active] + [0]:
        packet = remaining if not x else remaining & (req[x] | low[x] if x & w else 0)
        # Close under both sets of prerequisites.
        while True:
            previous = packet
            for y in bits(previous):
                packet |= remaining & (req[y] | low[y])
            if previous == packet:
                break
        while packet:
            y = next(y for y in bits(packet) if (req[y] | low[y]) & packet == y)
            packet ^= y
            remaining ^= y
            new.append(y)
            stats['early_packet_members'] += bool(x)
        if x:
            new.append(x)
    assert not remaining
    assert greedy(f, new) == greedy(f, order)
    stats['moves'] += tuple(new) != order
    stats['packets'] += 1


def check_filter(h, order, stats):
    w = sum(order)
    for sample in subsets(w):
        vector = greedy(h, (x for x in order if x & sample))
        tight = [s for s in subsets(sample) if sum(vector[x] for x in bits(s)) == h[s]]
        earlier = 0
        for y in order:
            if sample & y:
                earlier |= y
                continue
            zero = [s for s in tight if h[s | y] == h[s]]
            least = sample
            for s in zero:
                least &= s
            assert not zero or least in zero
            assert (h[earlier | y] == h[earlier]) == (bool(zero) and least & earlier == least)
            stats['tests'] += 1
            stats['nontrivial_zero_sets'] += bool(zero and least)


def check(groups, layouts, stats):
    n = len(groups)
    full = (1 << n) - 1
    keys = tuple(bits(full))
    cols = [v for g in groups for v in g]
    owners = [x for x, g in zip(keys, groups) for _ in g]
    occ = (1 << len(cols)) - 1
    owner = dict(zip(bits(occ), owners))
    masks = [sum(i for i in bits(occ) if owner[i] & s) for s in range(full + 1)]

    @cache
    def r(s):
        return rank(cols[i.bit_length()-1] for i in bits(s))

    f = [r(s) for s in masks]
    df = heights(f, full)
    done = set()
    filters = {}
    for parts in layouts:
        old = basis = 0
        part = {}
        g = [0] * (full+1)
        for j, block in enumerate(parts):
            for x in bits(block):
                part[x] = j
            for i in bits(masks[block]):
                if r(basis | i) > r(basis):
                    basis |= i
            for s in range(full+1):
                g[s] += f[old | (s & block)] - f[old]
            old |= block
        assert old == full and r(basis) == f[full]
        edges = {(owner[i], owner[j]) for i in bits(basis) for j in bits(occ ^ basis)
                 if part[owner[i]] != part[owner[j]] and r(basis ^ i ^ j) == f[full]}
        dg = heights(g, full)
        assert all(dg[x] <= df[x] for x in keys)
        for order in permutations(keys):
            before = {x: i for i, x in enumerate(order)}
            bad = [(x, y) for x, y in edges if before[x] > before[y]]
            covers = {0}
            for x, y in bad:
                covers = {k | z for k in covers for z in (x, y)}
            for k in covers:
                if any(j != k and j & k == j for j in covers):
                    continue
                w = full ^ k
                o = tuple(x for x in order if x & w)
                fp, fm = greedy(f, o), greedy(f, o, k)
                gp, gm = greedy(g, o), greedy(g, o, k)
                assert all(gm[x] <= fp[x] and fm[x] <= gp[x] for x in o)
                for plus, minus, d in ((fp, fm, df), (gp, gm, dg)):
                    assert all(minus[x] <= plus[x] for x in o)
                    assert sum(plus[x] != minus[x] for x in o) <= sum(d[x] for x in bits(k))
                stats['covers'] += 1
                stats['nonempty_covers'] += bool(k)
                if (k, order) not in done:
                    done.add((k, order))
                    check_packets(f, w, k, order, fp, fm, stats)

                # The helper f^+ minus the g^- vector on legal ideals.
                req = dependencies(g, w, k, gm)
                for x, y in edges:
                    if x & w and y & w:
                        req[y] |= x
                for x in o:
                    for y in bits(req[x]):
                        req[x] |= req[y]
                h = {}
                for s in range(w+1):
                    if s & k:
                        continue
                    z = 0
                    for x in bits(s):
                        z |= req[x]
                    h[s] = f[z] - sum(gm[x] for x in bits(z))
                code = (o, tuple(h.values()))
                if code not in filters:
                    jumps = {0: 0}
                    for s in h:
                        if s:
                            jumps[s] = max(jumps[s ^ x] + (h[s] > h[s ^ x]) for x in bits(s))
                    filters[code] = jumps[w]
                    assert all(h[s] <= h[s | x] for s in h for x in bits(w ^ s))
                    assert all(h[s & t] + h[s | t] <= h[s] + h[t] for s in h for t in h)
                    check_filter(h, o, stats)
                assert filters[code] <= sum(df[x] + dg[x] for x in bits(k))
    stats['inputs'] += 1


if __name__ == '__main__':
    stats = Counter()
    for a, b, c in product(range(8), repeat=3):
        check([[1, a], [2], [4, b], [c]], [(3, 12), (4, 3, 8)], stats)
    rng = Random(23)
    for _ in range(12):
        check([[rng.randrange(64) for _ in range(i)] for i in (2, 3, 1, 2, 1)],
              [(5, 18, 8), (16, 15)], stats)
    assert all(stats[x] for x in ('nonempty_covers', 'moves', 'early_packet_members',
                                  'nontrivial_zero_sets'))
    print(dict(stats))
