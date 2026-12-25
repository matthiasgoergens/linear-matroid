"""Check hidden-packet stopping, witnesses and terminal projections on small matroids.

The partition is used only by the assertions. The simulated client uses the
current minor, its connected components, and the next sampled cell split.
"""
from bisect import bisect_right
from collections import Counter
from itertools import groupby
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_packet_greedy import subsets


def exchanges(rank, ids, base):
    return [(x, y) for x in base for y in ids - base
            if rank((base - {x}) | {y}) == len(base)]


def components(rank, ids):
    # Use ID order rather than the unknown optimum to get a structural split.
    basis = scan(rank, set(), sorted(ids))
    parts = {i: frozenset({i}) for i in ids}
    for x, y in exchanges(rank, ids, basis):
        merged = parts[x] | parts[y]
        for z in merged:
            parts[z] = merged
    return set(parts.values())


def trial(rank, order, packets, anchors, h, shift, stats):
    ids = frozenset(order)
    pos = {x: j for j, x in enumerate(order)}
    pid = {x: i for i, group in enumerate(packets) for x in group}
    assert [pid[x] for x in order] == sorted(pid.values())
    r = {s: rank(s) for s in subsets(ids)}
    optimum = frozenset(scan(r.__getitem__, frozenset(), order))
    neighbours = [set() for _ in packets]
    for x, y in exchanges(r.__getitem__, ids, optimum):
        i, j = pid[x], pid[y]
        if i != j:
            neighbours[i].add(j)
            neighbours[j].add(i)
    ranks = sorted(pos[x] for x in anchors)
    slots = {x: bisect_right(ranks, pos[x]) + shift for x in ids}
    last = [-1 for _ in packets]
    together = [set() for _ in packets]
    finished = set()

    def projected(part, minor):
        # Check *every* rank against contraction of all external winners.
        outside = frozenset(optimum - part)
        for s in subsets(part):
            assert minor(s) == r[outside | s] - len(outside)
        stats['projections'] += 1

    def visit(part, contracted, m):
        def minor(s):
            return r[contracted | s] - r[contracted]

        for comp in components(minor, part):
            projected(comp, minor)
            ordered = sorted(comp, key=pos.get)
            present = {pid[x] for x in comp}
            assert len({slots[x] >> (h+1-m) for x in comp}) == 1
            if m > h or len(comp) <= 2**m:
                stats['terminals'] += 1
                assert not (comp & finished)
                finished.update(comp)
                earlier = frozenset()
                for i in sorted(present):
                    together[i].update(present - {i})
                    frag = comp & packets[i]
                    projected(frag, lambda s: minor(earlier | s) - minor(earlier))
                    earlier |= frag
                continue
            for i in present:
                last[i] = m
                if len(packets[i]) > 2**m:
                    continue
                # A cross exchange in this component may point either way.
                # Check the nearest global neighbour on that same side.
                adjacent = neighbours[i] & present
                assert adjacent
                for direction in {-1, 1}:
                    if not any(direction*(j-i) > 0 for j in adjacent):
                        continue
                    j = min((j for j in neighbours[i] if direction*(j-i) > 0),
                            key=lambda j: abs(j-i))
                    cell = slots[ordered[0]] >> (h+1-m)
                    assert any(slots[y] >> (h+1-m) == cell for y in packets[j])
                    stats['contacts'] += 1
            lo = contracted
            for _, block in groupby(ordered, key=lambda x: slots[x] >> (h-m)):
                child = frozenset(block)
                visit(child, lo, m+1)
                lo |= child

    visit(ids, frozenset(), 0)
    assert finished == ids
    for i, group in enumerate(packets):
        bound = len(ids) if last[i] == h else len(group)*2**(last[i]+1)
        assert len(together[i]) <= bound
        stats['degrees'] += 1
    stats['trials'] += 1


if __name__ == '__main__':
    rng = Random(50137)
    counts = Counter()
    for _ in range(1000):
        order = rng.sample(range(8), 8)
        cuts = [0] + sorted(rng.sample(range(1, 8), rng.randrange(8))) + [8]
        packets = [frozenset(order[a:b]) for a, b in zip(cuts, cuts[1:])]
        h = rng.randrange(4)
        anchors = rng.choices(order, k=2**h)
        shift = rng.randrange(2**h)
        cols = rng.choices(range(16), k=8)
        for rank in (vamos, lambda s: len(greedy(cols, (), s))):
            trial(rank, order, packets, anchors, h, shift, counts)
    print(dict(counts))
