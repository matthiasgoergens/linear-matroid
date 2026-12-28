"""Test the three-candidate decoder for charged cube satellites.

A node [lo, hi) cuts at k into [lo, k) and [k, hi). Its cut location
is the location of rank k, the first item sent to the right child.
"""
from collections import Counter
from itertools import permutations
from random import Random


def trees(lo, hi):
    if hi-lo == 1:
        yield {}
        return
    for k in range(lo+1, hi):
        for a in trees(lo, k):
            for b in trees(k, hi):
                yield {(lo, hi): k, **a, **b}


def random_tree(n, rng, mode):
    cuts = {}
    stack = [(0, n)]
    while stack:
        lo, hi = stack.pop()
        if hi-lo == 1:
            continue
        kind = rng.randrange(4) if mode == 4 else mode
        if kind == 0:
            k = (lo+hi)//2
        elif kind == 1:
            k = lo+1
        elif kind == 2:
            k = hi-1
        else:
            k = rng.randrange(lo+1, hi)
        cuts[lo, hi] = k
        stack.extend([(lo, k), (k, hi)])
    return cuts


def locations(d):
    # (home, ID) with IDs 0..2d-1 resident and 2d..3d-1 in flight.
    return [[(i, j) for j in range(2*d)] +
            [(i ^ (1 << b), 2*d+b) for b in range(d)]
            for i in range(1 << d)]


def first(cuts, n, left, right):
    """First cut breaking the closed interval [left, right] of ranks."""
    lo, hi = 0, n
    while True:
        k = cuts[lo, hi]
        if k <= left:
            lo = k
        elif right < k:
            hi = k
        else:
            return lo, hi, k


def decoder(a, node, width):
    lo, hi, k = node
    choices = {lo//width, (hi-1)//width}
    diff = a ^ (k//width)
    if diff:
        choices.add(a ^ (1 << (diff.bit_length()-1)))
    return choices


def trial(d, rows, cuts, stats):
    width = 3*d
    n = width*(1 << d)
    pos = {label: i*width+j for i, row in enumerate(rows) for j, label in enumerate(row)}
    charged = set()
    for x in range(1 << d):
        for b in range(d):
            y = x ^ (1 << b)
            if y < x:
                continue
            touched = first(cuts, n, x*width, (y+1)*width-1)
            c = touched[2]//width
            assert x <= c <= y
            a = x if (c >> b) & 1 else y
            target = a ^ (1 << b)
            assert (a ^ c).bit_length() == b+1
            satellite = a, 2*d+b
            assert satellite not in charged
            charged.add(satellite)
            p = pos[satellite]
            assert p//width == target
            # A home split or a separation is exactly a cut through the
            # hull of the satellite and all ranks of its home location.
            final = first(cuts, n, min(p, a*width), max(p, (a+1)*width-1))
            lo, hi, k = final
            assert lo <= a*width and (a+1)*width <= hi and lo <= p < hi
            choices = decoder(a, final, width)
            assert target in choices and len(choices) <= 3
            if final != touched:
                # The first cut shaved off a piece of the destination.
                assert touched[2]//width == target
                assert target in {lo//width, (hi-1)//width}
                stats['later node'] += 1
            else:
                assert (a ^ (k//width)).bit_length() == b+1
            if (a ^ (k//width)).bit_length() != b+1:
                stats['boundary required'] += 1
            if target not in {lo//width, (hi-1)//width}:
                stats['bit required'] += 1
            stats['home split'] += a*width < k < (a+1)*width
            stats['between locations'] += k % width == 0
            stats['three distinct'] += len(choices) == 3
    assert 2*len(charged) == d*(1 << d)
    stats['charges'] += len(charged)
    stats['satellites'] += d*(1 << d)
    stats['trials'] += 1


if __name__ == '__main__':
    rng = Random(95731)
    counts = Counter()
    x, y = locations(1)
    for tree in trees(0, 6):
        for a in permutations(x):
            for b in permutations(y):
                trial(1, [a, b], tree, counts)
    assert counts['trials'] == 42*36
    for d in range(2, 8):
        for mode in range(5):
            for _ in range(10 if mode in (1, 2) else 40):
                rows = locations(d)
                for row in rows:
                    rng.shuffle(row)
                trial(d, rows, random_tree(3*d*(1 << d), rng, mode), counts)
    assert counts['boundary required'] and counts['bit required']
    print(dict(counts))
