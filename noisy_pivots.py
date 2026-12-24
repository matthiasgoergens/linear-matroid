"""Noisy packet predictor. No weight access except the comparison oracle.

A packet is a same-colour antichain. Its winners need only approximate
a prefix in the actual order. Use exact repair separately on the output.
"""
from chain_pivots import layers, dilworth, positions, merge_chains


def fit(sample, winning):
    """Return left and right boundary pivots of an empirical optimum."""
    score = best = cut = 0
    for i, x in enumerate(sample):
        score += 1 if x in winning else -1
        if score > best:
            best, cut = score, i+1
    return (sample[cut-1] if cut else None,
            sample[cut] if cut < len(sample) else None)


def taper(sample, winning, packet, before, k, rng, yes, no):
    """Full blocks end at every kth sample. Only unanimous blocks vote."""
    blocks = []
    prev = set()
    for end in range(k, len(sample)+1, k):
        x = sample[end-1]
        prefix = (before[x] & packet) | {x}
        votes = {z in winning for z in sample[end-k:end]}
        blocks.append((votes.pop() if len(votes) == 1 else None, prefix-prev))
        prev = prefix
    for bit, out in [(True, yes), (False, no)]:
        run = 0
        for vote, labels in (reversed(blocks) if bit else blocks):
            if vote is not bit:
                run = 0
                continue
            # A loser block needs a losing left boundary as well.
            # Suppress just the first block of each loser run.
            if (bit or run) and rng.randrange(1 << max(0, k-run)) == 0:
                out.update(labels)
            run += 1


def predict(pred, color, rank, cheaper, rng, stride=1, trace=None, block=0):
    """pred contains all strict predecessors of each integer label."""
    if stride < 1:
        raise ValueError('stride must be positive')
    live = set(pred)
    guessed = set()
    if not live:
        return guessed
    layer, packets = layers(live, pred, color)
    paths = {i: dilworth(items, pred)[1] for i, items in layer.items()}
    qbits = (len(set(color.values()))-1).bit_length()
    stride = max(stride, 1+qbits, (block**2).bit_length())
    start = max(layer)//stride*stride
    for j in range(start, -1, -stride):
        pivots = []
        for i in range(max(layer), j-1, -1):
            sample = []
            for path in paths.get(i, ()):
                if rng.randrange(1 << j) == 0:
                    a = [x for x in path if x in live]
                    if a:
                        sample.append(a)
            if sample:
                ordered = merge_chains(sample, cheaper)
                pivots = merge_chains([pivots, ordered], cheaper)

        before = {x: set(pivots[:k]) for k, x in enumerate(pivots)}
        for i, chains in paths.items():
            for path in chains:
                rest = [x for x in path if x in live and x not in before]
                if j-i >= qbits+1:
                    for x, k in zip(pivots, positions(rest, pivots, j-i, cheaper)):
                        before[x].update(rest[:k])
                else:
                    bits = qbits + 1 + 2*max(0, i-j)
                    for y, k in zip(rest, positions(pivots, rest, bits, cheaper)):
                        for x in pivots[k:]:
                            before[x].add(y)
        winning, groups = set(), {}
        for x in pivots:
            base = frozenset(guessed | before[x])
            if rank(base | {x}) > rank(base):
                winning.add(x)
            groups.setdefault(id(packets[x]), []).append(x)

        yes, no = set(), set()
        for sample in groups.values():
            packet = packets[sample[0]] & live
            if block:
                taper(sample, winning, packet, before, block, rng, yes, no)
                continue
            last, first = fit(sample, winning)
            if last is not None:
                yes.update(packet & before[last])
                yes.add(last)
            if first is not None:
                no.update(packet-before[first])
        # A sampled pivot has an exact answer in the current minor.
        # The fit only extrapolates to unsampled labels.
        yes.difference_update(pivots)
        yes.update(winning)
        no.difference_update(winning)
        no.update(set(pivots)-winning)
        assert not yes & no and set(pivots) <= yes | no
        if trace is not None:
            trace(j, live, packets, before, winning, yes, no)
        guessed |= yes
        live -= yes | no
    assert not live
    return guessed
