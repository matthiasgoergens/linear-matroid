"""Two batched spans with overlapping blocks, checked against full data."""
from random import Random
from itertools import product

rng = Random(728)


def subsets(a):
    b = a
    while True:
        yield b
        if not b:
            break
        b = (b - 1) & a


def bits(a):
    while a:
        yield a & -a
        a &= a - 1


def union(seq):
    out = 0
    for s in seq:
        out |= s
    return out


def span(active, fn):
    report = 0
    for b in rng.sample(list(bits(active)), active.bit_count()):
        if fn(report | b) > fn(report):
            report |= b
    return report


def check():
    # A GF(2) rank cost on comparison cells, with groups sharing cells.
    cols = {1 << i: rng.randrange(64) for i in range(12)}
    groups = {1 << i: rng.randrange(4096) & rng.randrange(4096) for i in range(6)}
    active = rng.randrange(4096)

    def rank(mask):
        pivots = {}
        for b in bits(mask):
            x = cols[b]
            while x:
                p = x.bit_length()
                if p not in pivots:
                    pivots[p] = x
                    break
                x ^= pivots[p]
        return len(pivots)

    def cells(rows):
        return union(groups[i] for i in bits(rows))

    tasks = []
    blocks = []
    for _ in range(3):
        block, t, a = rng.randrange(1, 64), rng.randrange(1, 8), rng.randrange(1, 4)
        colour = {i: rng.randrange(a) for i in bits(block)}
        blocks.append((block, t, a))
        for j in range(a):
            s = sum(i for i in colour if colour[i] == j)
            tasks.append((block, t, s, cells(s)))

    p = span(active, lambda x: sum(min(t, rank(x & mask)) for _, t, _, mask in tasks))

    def residual(x):
        return sum(min(t, rank((p & mask) | (x & groups[i]))) - min(t, rank(p & mask))
                   for b, t, s, mask in tasks for i in bits(b ^ s))

    q = span(active, residual)
    menus = []
    for b, t, a in blocks:
        offers = {0: 0}
        for block, threshold, s, mask in tasks:
            if (b, t) != (block, threshold):
                continue
            for ext in subsets(b ^ s):
                report = (p & mask) | (q & cells(ext))
                if rank(report) < t:
                    offers[s | ext] = report
        for w in subsets(b):
            if (b ^ w).bit_count() < a and rank(active & cells(w)) < t:
                assert w in offers
        menus.append(offers.items())
    count = 0
    for choice in product(*menus):
        w = union(i for i, _ in choice)
        report = union(z for _, z in choice)
        assert report & ~(active & cells(w)) == 0
        assert rank(report) == rank(active & cells(w))
        count += 1
    return count


if __name__ == "__main__":
    print(sum(check() for _ in range(1000)), "combined offers passed")
