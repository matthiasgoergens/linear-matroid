"""One certification pass. Labels are distinct powers of two.
Each partition is a list of disjoint bit masks, coarsening the previous one.
less(x, y) compares original label keys. All structural work is free.
"""
from functools import cmp_to_key


def bits(mask):
    while mask:
        x = mask & -mask
        yield x
        mask ^= x


def prepare(rank, ground, levels, less):
    sort_key = cmp_to_key(lambda a, b: -1 if less(a[-1], b[-1]) else 1)
    packs = [(i,) for i in bits(ground)]
    history = []
    for blocks in levels:
        merged = []
        stage = []
        for block in blocks:
            local = sorted((p for p in packs if p[-1] & block), key=sort_key)
            assert all(sum(p) & ~block == 0 for p in local)
            pairs = [sum(local[i:i+2], ()) for i in range(0, len(local), 2)]
            merged.extend(pairs)
            stage.append((block, pairs))
        assert sum(sum(p) for p in merged) == ground
        history.append(stage)
        packs = merged
    order = [i for p in sorted(packs, key=sort_key) for i in p]
    basis = 0
    for i in order:
        if rank(basis | i) > rank(basis):
            basis |= i

    neighbors = {y: sum(x for x in bits(basis)
                        if rank((basis ^ x) | y) == rank(basis))
                 for y in bits(ground ^ basis)}
    return history, basis, neighbors


def certify(rank, ground, levels, less):
    history, basis, neighbors = prepare(rank, ground, levels, less)
    safe = ground ^ basis
    witnesses = []
    for stage in reversed(history):
        drop = 0
        for block, pairs in stage:
            seen = 0
            rows = []
            for pair in pairs:
                fresh = 0
                for y in pair:
                    if safe & y:
                        fresh |= neighbors[y] & ~block & ~seen
                if fresh:
                    x = fresh & -fresh
                    z = next(y for y in pair if y & safe and neighbors[y] & x)
                    rows.append((x, z))
                    drop |= sum(pair) & safe
                seen |= fresh
            witnesses.append((block, rows))
        safe ^= drop
    return safe, basis, witnesses
