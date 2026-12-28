"""Check chain joins for every hidden subset chosen after a transcript.

The constructor sees weights only in the comparator. The verifier sees the
actual order and can choose cuts and discard labels in hindsight. Parameters
are deliberately small to force straddling packs and nonempty residuals.
"""
from collections import Counter
from functools import cmp_to_key
from random import Random


def labels(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def longest(mask, below):
    """Paths in the transitive closure may skip previously peeled labels."""
    best = {}

    def ending(x):
        if x not in best:
            start = max((ending(y) for y in labels(mask & below[x])),
                        key=len, default=[])
            best[x] = start + [x]
        return best[x]

    return max((ending(x) for x in labels(mask)), key=len, default=[])


def transcript(weights, length, capacity):
    n = len(weights)
    below = [0] * n
    nodes = []

    def compare(x, y):
        assert x != y
        before = weights[x] < weights[y]
        lo, hi = (x, y) if before else (y, x)
        below[hi] |= 1 << lo
        return -1 if before else 1

    def learn(items):
        sorted(items, key=cmp_to_key(compare))
        for x in range(n):
            for y in range(n):
                if below[y] >> x & 1:
                    below[y] |= below[x]
            assert not (below[x] >> x & 1)

    def make(lo, hi):
        mask = ((1 << hi) - 1) ^ ((1 << lo) - 1)
        if hi - lo <= 3:
            learn(range(lo, hi))
            nodes.append((mask, tuple(below), None))
            return mask
        mid = (lo + hi) // 2
        left, right = make(lo, mid), make(mid, hi)
        residual = 0
        peeled = []
        ends = set()
        for child in (left, right):
            while True:
                chain = longest(child, below)
                if len(chain) < length:
                    residual |= child
                    break
                blocks = []
                for i in range(0, len(chain), capacity):
                    block = chain[i:i+capacity]
                    blocks.append(sum(1 << x for x in block))
                    ends.update((block[0], block[-1]))
                peeled.append(blocks)
                child ^= sum(blocks)
        learn(list(ends))
        nodes.append((mask, tuple(below), (left, right, residual, peeled)))
        return mask

    make(0, n)
    return nodes


def check(weights, length, capacity, counts):
    nodes = transcript(weights, length, capacity)
    order = sorted(range(len(weights)), key=weights.__getitem__)
    survivors = {}
    for mask, below, join in nodes:
        inside = [x for x in order if mask >> x & 1]
        for y in inside:
            assert all(weights[x] < weights[y] for x in labels(below[y]))
        if join is not None:
            left, right, residual, peeled = join
            assert len(peeled) <= len(inside) // length
            assert residual + sum(map(sum, peeled)) == mask
            if residual:
                counts['joins with residual'] += 1
        # Enumerate every submask once per node. Child results are reusable
        # because even a subset chosen at the root induces local submasks.
        answer = survivors[mask] = {}
        sub = mask
        while True:
            seq = [x for x in inside if sub >> x & 1]
            keep = sub
            if join is not None:
                old = survivors[left][sub & left] | survivors[right][sub & right]
                cuts = [weights[x] for x, y in zip(seq, seq[1:])
                        if (left >> x & 1) != (left >> y & 1)]
                assert (old & residual).bit_count() <= 2 * (length - 1)
                keep = old & ~residual
                for cut in cuts:
                    for blocks in peeled:
                        hits = 0
                        for pack in blocks:
                            values = [weights[x] for x in labels(pack)]
                            if min(values) <= cut < max(values):
                                hits += 1
                                keep &= ~pack
                        assert hits <= 1
                loss = old.bit_count() - keep.bit_count()
                assert loss <= (2 * (length - 1) +
                                len(cuts) * capacity * (len(inside) // length))
                counts['residual losses'] += (old & residual).bit_count()
                counts['straddler losses'] += (old & ~residual & ~keep).bit_count()
                if keep & left and keep & right:
                    counts['cross-child chains'] += 1
            seen = 0
            for x in seq:
                if keep >> x & 1:
                    assert seen & ~below[x] == 0
                    seen |= 1 << x
            assert seen == keep
            answer[sub] = keep
            if not sub:
                break
            sub = (sub - 1) & mask
    counts['root subsets'] += len(answer)
    counts['orders'] += 1


if __name__ == '__main__':
    rng = Random(726)
    counts = Counter()
    for n in (7, 9, 12, 13):
        for length, capacity in ((2, 1), (2, 2), (3, 2), (3, 3)):
            for _ in range(3):
                check(rng.sample(range(n), n), length, capacity, counts)
    for key in ('residual losses', 'straddler losses', 'cross-child chains'):
        assert counts[key] > 0
    print(dict(counts))

    from chain_join import prepare
    for n in (0, 1, 17, 129, 513):
        for trial in range(4):
            w = rng.sample(range(n), n) if trial else list(range(n))
            calls = []
            def lt(x, y):
                calls.append((x, y))
                return w[x] < w[y]
            chain, pred, used = prepare(n, lt, cutoff=2, root_parts=4)
            assert used == len(calls)
            assert len(set(chain)) == len(chain)
            assert all(pred[b] >> a & 1 for a, b in zip(chain, chain[1:]))
            assert all(w[y] < w[x] for x in range(n) for y in labels(pred[x]))
            reach = [0]*n
            for a, b in calls:
                if w[b] < w[a]:
                    a, b = b, a
                reach[b] |= 1 << a
            for b in sorted(range(n), key=w.__getitem__):
                for a in labels(reach[b]):
                    reach[b] |= reach[a]
            assert all(p & ~r == 0 for p, r in zip(pred, reach))
    print('Chain implementation checks passed')
