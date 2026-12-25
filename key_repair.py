"""One-shot square repair with repeated keys and arbitrary predicted occurrences.

Occurrence IDs give the public tie order. key(i) is the opaque key of i.
Only order (sorting distinct keys) and least/greatest (batched set extrema
on keys) consult their priorities. This is a comparison-model prototype.
"""


def horizontal(rank, frozen, rows, sample, eligible, winners, key, least):
    """Return rows that lose when individually released from contraction."""
    contracted = frozen | (rows-sample)
    undecided = set(sample-winners)
    queries = {}
    full_rank = rank(contracted | winners)
    for i in rows-sample:
        fixed = (contracted-{i}) | winners
        if rank(fixed) == full_rank:
            # The other contractions already span i.
            undecided.add(i)
            continue
        # Each key needs just its earliest augmenting occurrence.
        first = {}
        for j in (sample | eligible | {i}) - winners:
            if rank(fixed | {j}) == full_rank:
                x = key(j)
                first[x] = min(j, first.get(x, j))
        queries[i] = first
    batch = [set(first) for first in queries.values()]
    for i, x in zip(queries, least(batch), strict=True):
        if queries[i][x] != i:
            undecided.add(i)
    return undecided


def vertical(rank, contracted, outside, sampled_keys, winners, key, greatest):
    """Return keys with an outsider winner when individually restored."""
    keep = {key(i) for i in winners & outside}
    fixed = contracted | winners
    full_rank = rank(fixed)
    queries = {}
    for i in outside:
        x = key(i)
        if x in sampled_keys or x in keep:
            continue
        if rank(fixed | {i}) > full_rank:
            keep.add(x)
            continue
        for j in winners:
            if rank((fixed-{j}) | {i}) < full_rank:
                continue
            # j belongs to the fundamental support of this occurrence.
            if key(j) != x:
                queries.setdefault(x, {x}).add(key(j))
            elif i < j:
                keep.add(x)
                break
    for x, last in zip(queries, greatest(list(queries.values())), strict=True):
        if x != last:
            keep.add(x)
    return keep


def square(rank, frozen, rows, outside, s, t, key, least, greatest, solve):
    """One square with sampled rows s, sampled outsider keys t and child solver."""
    def expand(keys):
        return {i for i in outside if key(i) in keys}

    sampled = expand(t)
    contracted = frozen | (rows-s)
    f = solve(contracted, s, sampled)
    v = horizontal(rank, frozen, rows, s, sampled, f, key, least)
    u = vertical(rank, contracted, outside, t, f, key, greatest)
    fixed = (rows-v) | (f & sampled)
    g = fixed | solve(frozen | fixed, v, sampled-f)
    h = solve(contracted, s & f, expand(u))
    w = horizontal(rank, frozen, rows, s, outside, h, key, least)
    z = vertical(rank, frozen, outside, t, g, key, greatest)
    fixed = (rows-w) | (h & outside)
    return fixed | solve(frozen | fixed, w & g, expand(z)-h)


def repair(rank, ground, rows, key, order, least, greatest, rng):
    """Return the exact canonical minimum basis. rows can be any subset."""
    ground, rows = set(ground), set(rows)
    if not rows <= ground:
        raise ValueError("prediction must be a subset of the ground set")
    n = len({key(i) for i in ground})
    limit = 2 * (n-1).bit_length()
    scales = []
    d = 2
    while d < limit:
        scales.append(d)
        d *= d

    def recurse(frozen, pred, outside, depth):
        if not pred and not outside:
            return set()
        if depth == 0:
            groups = {}
            for i in pred | outside:
                groups.setdefault(key(i), []).append(i)
            ans = set()
            base = rank(frozen)
            for x in order(set(groups)):
                for i in sorted(groups[x]):
                    if rank(frozen | ans | {i}) > base + len(ans):
                        ans.add(i)
            return ans

        denom = 4 * scales[depth-1]
        s = {i for i in pred if rng.randrange(denom) == 0}
        keys = {key(i) for i in outside}
        t = {x for x in keys if rng.randrange(denom) == 0}
        return square(rank, frozen, pred, outside, s, t, key, least, greatest,
                      lambda c, a, b: recurse(c, a, b, depth-1))

    return recurse(set(), rows, ground-rows, len(scales))
