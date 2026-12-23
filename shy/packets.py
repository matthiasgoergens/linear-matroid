"""Deterministic rank-12 packets. Uses common primitives from shy.py."""
from shy import _Key, _contract, _local


def bins(keys, grows, width=512):
    """Regroup F of one block with D of the next, including both ends."""
    pending = []
    for start in range(0, len(keys), width):
        mask = _local(keys[start:start+width], grows[start:start+width])
        deleted = [start+i for i, keep in enumerate(mask) if not keep]
        yield pending + deleted, len(deleted)
        pending = [start+i for i, keep in enumerate(mask) if keep]
    yield pending, 0


def compress(keys, batches):
    """Return witness lists headed by representatives, and canonical bits."""
    witnesses, heights = [], []
    debt = height = 0
    for items, k in batches:
        for i in range(0, len(items)-15, 16):
            packet = sorted(items[i:i+16], key=keys.__getitem__)
            witnesses.append(packet[11:])
            height += 1
            heights.append(height)
        pops, debt = divmod(debt+k, 12)
        height = max(0, height-pops)
        if heights:
            heights[-1] = height
    for i in range(len(heights)-2, -1, -1):
        heights[i] = min(heights[i], heights[i+1])
    return witnesses, [v > (heights[i-1] if i else 0)
                       for i, v in enumerate(heights)]


def solve(keys, grows):
    n = len(keys)
    if n <= 512:
        return _local(keys, grows)
    if 2*sum(grows) < n:
        complement = solve([x.flip() for x in reversed(keys)],
                           [not g for g in reversed(grows)])
        return [not x for x in reversed(complement)]

    groups, bits = compress(keys, bins(keys, grows))
    chosen = solve([keys[w[0]] for w in groups], bits)
    cert = [False]*n
    for w, take in zip(groups, chosen):
        if take:
            for i in w:
                cert[i] = True
    rest = [i for i, take in enumerate(cert) if not take]
    assert 64*(len(groups)+len(rest)) <= 63*n
    ans = solve([keys[i] for i in rest], _contract(grows, cert))
    for i, take in zip(rest, ans):
        cert[i] = take
    return cert


def survivors(values, grows):
    if len(values) != len(grows):
        raise ValueError("one grow bit is required per insertion")
    return solve([_Key(x, i) for i, x in enumerate(values)], list(map(bool, grows)))
