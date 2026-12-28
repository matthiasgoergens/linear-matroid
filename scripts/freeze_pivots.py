"""Noisy chain pivots with an exact fallback for detected inversions."""
from chain_pivots import dilworth, layers, merge_chains, positions


def decide(left, right, probes, winners, rng, yes, no, hold):
    losers_left = left & (probes - winners)
    winners_right = right & probes & winners
    if losers_left and winners_right:
        hold.update(left | right)
    elif len(winners_right) >= 2 and rng.randrange(2):
        yes.update(left)
    elif len(losers_left) >= 2 and rng.randrange(2):
        no.update(right)


def predict(pred, color, rank, cheaper, rng, trace=None):
    """All comparisons go through cheaper. The returned set still needs repair."""
    active, fixed, frozen = set(pred), set(), []
    if not active:
        return fixed
    layer, packets = layers(active, pred, color)
    paths = {i: dilworth(items, pred)[1] for i, items in layer.items()}
    stride = 1 + (len(set(color.values()))-1).bit_length()
    start = max(layer)//stride*stride
    for j in range(start, -1, -stride):
        scale = 1 << j
        pivots, cuts, probes = [], set(), set()
        for i in range(max(layer), j-1, -1):
            sample = []
            for path in paths.get(i, ()):
                mark = rng.randrange(scale) == 0
                test = rng.randrange(scale) == 0
                if mark or test:
                    part = [x for x in path if x in active]
                    if mark:
                        cuts.update(part)
                    if test:
                        probes.update(part)
                    if part:
                        sample.append(part)
            if sample:
                pivots = merge_chains([pivots, merge_chains(sample, cheaper)], cheaper)

        if not j:
            pivots = merge_chains([pivots, frozen], cheaper)
        before = {x: set(pivots[:r]) for r, x in enumerate(pivots)}
        if j:
            for x, count in zip(pivots, positions(frozen, pivots, 0, cheaper)):
                before[x].update(frozen[:count])
        for i, chains in paths.items():
            for path in chains:
                rest = [x for x in path if x in active and x not in before]
                if j-i >= stride:
                    for x, count in zip(pivots, positions(rest, pivots, j-i, cheaper)):
                        before[x].update(rest[:count])
                else:
                    bits = stride + 2*max(0, i-j)
                    for y, count in zip(rest, positions(pivots, rest, bits, cheaper)):
                        for x in pivots[count:]:
                            before[x].add(y)
        winners, groups = set(), {}
        for x in pivots:
            base = frozenset(fixed | before[x])
            if rank(base | {x}) > rank(base):
                winners.add(x)
            if x in cuts:
                groups.setdefault(id(packets[x]), []).append(x)

        yes, no, hold = set(winners), before.keys()-winners, set()
        if j:
            for delimiters in groups.values():
                packet = packets[delimiters[0]] & active
                for r in range(rng.randrange(2), len(delimiters)-2, 2):
                    a, b, c = delimiters[r:r+3]
                    left = packet & (before[b]-before[a])
                    right = packet & (before[c]-before[b])
                    if max(len(left), len(right)) <= 3*scale:
                        decide(left, right, probes, winners, rng, yes, no, hold)
            hold.difference_update(before)
            yes.difference_update(before)
            yes.update(winners)
            no.difference_update(winners)
        assert not (yes & no or hold & (yes | no))
        if trace:
            trace(j, active, frozen, before, winners, yes, no, hold)
        fixed |= yes
        active -= yes | no | hold
        if hold:
            ordered = merge_chains([[x] for x in hold], cheaper)
            frozen = merge_chains([frozen, ordered], cheaper)
    assert not active
    return fixed
