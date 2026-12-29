"""Test local rank-sum optima and all witnesses of the coloured optimum."""
from check_fractional_probes import check
from check_stable_probes import larger


def split(m, low, high, stats, d=3):
    X = (1 << d) - 1
    pref = [((1 << i)-1) << d for i in range(m+1)]
    bits = [1 << x for x in range(d)]
    anchors = [1 << (d+i) for i in range(m)]

    def gains(table, mask):
        return [table[mask | b] - table[mask | a] for a, b in zip(pref, pref[1:])]

    scores = []
    words = []
    for j in range(X+1):
        r = X ^ j
        scores.append((sum(low[j | p]+high[r | p] for p in pref), j.bit_count()))
        words.append(tuple(zip(gains(high, r), gains(low, j))))
    # Independently run greedy on the two coloured copies. Enumerate
    # partitions witnessing independence after each accepted copy.
    valid = {j for j in range(X+1) if low[j] == j.bit_count()}
    live = valid
    red = blue = 0
    for y in anchors:
        keep = {j for j in live if high[(X ^ j) | red | y] > high[(X ^ j) | red]}
        if keep:
            live = keep
            red |= y
        keep = {j for j in live if low[j | blue | y] > low[j | blue]}
        if keep:
            live = keep
            blue |= y
    assert live == {j for j, w in enumerate(words) if j in valid and w == max(words[k] for k in valid)}
    assert not (blue & ~red)
    assert red.bit_count() + blue.bit_count() == m
    stats['coloured witnesses'] += len(live)
    stats['tables'] += 1

    for j in range(X+1):
        local = all(scores[j] >= scores[j ^ x] for x in bits)
        assert j not in live or local, (j, scores, words, live)
        if not local:
            continue
        stats['local optima'] += 1
        stats['non-global'] += scores[j] < max(scores)
        r = X ^ j
        assert 2*j.bit_count() >= m
        assert all(a >= b for a, b in words[j])
        for x in bits:
            if x & j:
                t = next(i for i, p in enumerate(pref) if high[r | p | x] == high[r | p])
                assert t > 0
                p = pref[t-1]
                assert low[j | p] > low[(j ^ x) | p]
                if j in live:
                    support = [y for y in anchors if y & red and
                               high[r | (red ^ y) | x] == d]
                    assert max(support) == anchors[t-1]
                stats['probes'] += 1
            else:
                t = next(i for i, p in enumerate(pref) if low[j | p | x] == low[j | p])
                assert high[r | pref[t]] > high[(r ^ x) | pref[t]]


if __name__ == '__main__':
    check(split)
    larger(split)
