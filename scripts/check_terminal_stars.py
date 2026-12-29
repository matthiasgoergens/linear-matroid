"""Check last-neighbour scheduling and recovery on labelled bipartite graphs.

Winner IDs increase with weight. Outsider IDs fix the tie order. Hence
enumerating all graphs covers all orders within both tables. A linear
extension may place outsiders anywhere after their own neighbours.
"""
from collections import Counter
from itertools import product
from check_future_trees import bits, forest


def audit(rows, cols, cap, edges, stats):
    mask = rows | cols
    active = sum(x for x in bits(rows) if sum(a == x for a, _ in edges) >= 2)
    time = {y: max((x for x, b in edges if b == y and x & active), default=0)
            for y in bits(cols)}
    closed = []
    live = rows
    for y in sorted(time, key=lambda y: (time[y], y)):
        live |= y
        comp = next(c for c in forest(live, edges)[0] if c & y)
        if comp.bit_count() > cap:
            closed.append((comp, time[y], y))
            live ^= comp
    remainder = forest(live, edges)[0]
    augmented = [c for c, _, _ in closed]
    left = []
    for c, p, _ in closed:
        for x, y in edges:
            if x & c and not y & c:
                assert x <= p and p <= time[y]
    for t in remainder:
        senders = [i for i, (c, _, _) in enumerate(closed)
                   if any(x & c and y & t for x, y in edges)]
        if (t & cols).bit_count() == 1 and senders:
            augmented[max(senders)] |= t
            stats['attached'] += 1
            stats['several_senders'] += len(senders) > 1
            stats['private_rows'] += bool(t & rows)
        else:
            left.append(t)

    # Decode without access to times other than the trigger clocks.
    restored = []
    for a, (_, p, z) in zip(augmented, closed):
        for y in bits(a & cols):
            if y > z and (p, y) in edges:
                star = y | sum(x for x, b in edges if b == y and not x & active)
                assert star & a == star
                a ^= star
                left.append(star)
        restored.append(a)
    assert restored == [c for c, _, _ in closed]
    assert sorted(left) == sorted(remainder)
    assert sum(restored + left) == mask
    stats['splits'] += 1


if __name__ == '__main__':
    counts = Counter()
    for r, s in [(3, 4), (4, 3)]:
        rows = (1 << r) - 1
        cols = ((1 << s) - 1) << r
        pairs = list(product(bits(rows), bits(cols)))
        for code in range(1 << len(pairs)):
            edges = {e for i, e in enumerate(pairs) if code & (1 << i)}
            for cap in range(1, r+s):
                audit(rows, cols, cap, edges, counts)
    print(dict(counts))
    assert all(counts[k] for k in ('attached', 'several_senders', 'private_rows'))
