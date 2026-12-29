"""Exhaust bipartite graphs, packet thresholds and closure caps.

Row bits are in true cheap-first order. Column bits encode public IDs.
For a column y, the latest incident row is a lower bound on where y can
appear. This checks all interleavings consistent with the edges at once.
"""
from collections import Counter
from functools import cache
from itertools import product

from check_future_trees import bits


def audit(r, s, edges, counts):
    rows = (1 << r)-1
    cols = ((1 << s)-1) << r
    adj = {v: 0 for v in bits(rows | cols)}
    for x, y in edges:
        adj[x] |= y
        adj[y] |= x

    @cache
    def neighbours(mask):
        out = 0
        for v in bits(mask):
            out |= adj[v]
        return out

    @cache
    def components(mask):
        groups = []
        while mask:
            c = mask & -mask
            while extra := neighbours(c) & mask & ~c:
                c |= extra
            groups.append(c)
            mask ^= c
        return groups

    counts['graphs'] += 1
    for k in range(1, r+s):
        packets = []
        pending = cols
        for p in [0, *bits(rows)]:
            future = rows & ~(2*p-1) if p else rows
            for c in components(cols | future):
                packet = c & cols
                if packet & pending and packet.bit_count() <= k:
                    assert packet & pending == packet
                    touching = packet & adj[p] if p else packet
                    assert touching
                    key = max(bits(touching))
                    packets.append((p, key, packet))
                    pending ^= packet
        assert not pending
        packets.sort()
        counts['positive_ties'] += sum(0 < a[0] == b[0]
                                       for a, b in zip(packets, packets[1:]))

        for cap in range(k, r+s):
            live = rows
            closed = []
            for p, key, packet in packets:
                live |= packet
                c = next(c for c in components(live) if c & packet)
                assert c & packet == packet
                if c.bit_count() > cap:
                    closed.append((c, p, key))
                    live ^= c
                    counts['multi_trigger'] += packet.bit_count() > 1

            attached = [[] for _ in closed]
            for t in components(live):
                assert t.bit_count() <= cap
                senders = [i for i, (c, _, _) in enumerate(closed)
                           if neighbours(t & cols) & c]
                if t.bit_count() <= k and senders:
                    attached[max(senders)].append(t)
                    counts['several_senders'] += len(senders) > 1

            for (c, p, key), terminals in zip(closed, attached):
                for x in bits(c & rows):
                    for y in bits(adj[x] & ~c):
                        assert x <= p <= max(bits(adj[y]))
                        counts['crossings'] += 1
                # Trigger clock and tie key alone must distinguish the
                # attached atoms from any partition of the internal block.
                augmented = c | sum(terminals)
                marked = augmented & adj.get(p, 0) & ~(2*key-1)
                assert not marked & c
                for t in terminals:
                    assert marked & t
                    counts['attached'] += 1
                    counts['partly_marked'] += bool(t & cols & ~marked)
                    counts['multi_terminal'] += (t & cols).bit_count() > 1
            counts['splits'] += 1


if __name__ == '__main__':
    stats = Counter()
    for r, s in [(3, 3), (3, 4), (4, 3)]:
        pairs = list(product(bits((1 << r)-1), bits(((1 << s)-1) << r)))
        for code in range(1 << len(pairs)):
            audit(r, s, [e for i, e in enumerate(pairs) if code >> i & 1], stats)
    print(dict(stats))
    assert all(stats[k] for k in ('multi_trigger', 'positive_ties', 'partly_marked'))
