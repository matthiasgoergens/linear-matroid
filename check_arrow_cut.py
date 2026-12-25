"""Check one-sided rounding with old comparisons and arrow reports."""
from random import Random
from collections import Counter
from check_block_anchor import scan


def trial(rng, stats):
    n = rng.randrange(4, 20)
    cols = [rng.randrange(2**(n//2)) for i in range(n)]
    order = rng.sample(range(n), n)
    pos = {x:i for i,x in enumerate(order)}
    G = scan(cols, order)
    pred = {}
    anchors = set(rng.sample(order, rng.randrange(n)))
    points = anchors | {i for i in order if rng.random() < .2}
    gap = {i:sum(pos[a] < pos[i] for a in anchors) for i in order}
    lower, reports, tight = {}, {}, {}
    for i in order:
        pred[i] = set()
        for j in order[:pos[i]]:
            if rng.random() < .1:
                pred[i] |= {j} | pred[j]
        bins = [0]
        for _ in anchors:
            bins.append(bins[-1] + int(rng.random() < .5))
        reports[i] = bins
        left = bins.index(bins[gap[i]])
        lower[i] = pos[i] if i in points else (sorted(pos[a] for a in anchors)[left-1] if left else -1)
        tight[i] = max([lower[i]] + [lower[j] for j in pred[i]])
        stats['propagations'] += tight[i] > lower[i]
    # Public topological order within each tie, with points first.
    rounded = sorted(order, key=lambda x:(tight[x],x not in points,len(pred[x]),x))
    assert all(rounded.index(j) < rounded.index(i) for i in order for j in pred[i])
    for i in scan(cols, rounded) - G:
        circuit = {j for j in G if len(scan(cols, (G-{j})|{i})) == len(G)}
        stats['new winners'] += 1
        y = max(circuit - pred[i], key=pos.get)
        assert i not in points and lower[i] < pos[y] < pos[i]
        assert reports[i][gap[i]] == reports[i][gap[y]]
        stats['anchor partners'] += y in anchors
        stats['protected latest'] += max(circuit, key=pos.get) != y


if __name__ == '__main__':
    rng = Random(85139)
    stats = Counter()
    for _ in range(15000):
        trial(rng, stats)
    assert min(stats.values()) > 0
    print(stats)
