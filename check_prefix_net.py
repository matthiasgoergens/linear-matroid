"""Check two-stage sampling of a common hitting set for hidden prefixes.

The sampled-prefix oracle is simulated by sorting. Full key ranks are
otherwise used only by the reference check, never to choose the repairs.
"""
from collections import Counter
from random import Random


def build(n, rows, first, ell, b, cap, rng):
    sample = {y for y in range(n) if rng.randrange(b) == 0}
    lists = [first(row & sample, cap) for row in rows]
    marked = {y for y in sample if rng.randrange(ell) < b}
    missed = [a for a in lists if len(a) == cap and marked.isdisjoint(a)]
    net = marked | {a[0] for a in missed}
    assert net <= sample
    assert len(net) <= len(marked) + len(missed)
    assert all(not net.isdisjoint(a) for a in lists if len(a) == cap)
    return sample, net, len(missed)


def trial(n, scaled, rng, stats):
    ell = n.bit_length()   # ceil(log2(n + 1))
    b = ell.bit_length()
    cap = max(1, ell // 4) if scaled else 8 * ell
    width = 2 * cap * b
    rank = rng.sample(range(n), n)
    sizes = [0, n, min(n, width), min(n, width - 1)]
    sizes.extend(rng.randrange(n + 1) for _ in range(rng.randrange(min(n, 96) - 3)))
    rows = [set(rng.sample(range(n), s)) for s in sizes]
    assert len(rows) <= n

    def first(keys, k):
        return sorted(keys, key=rank.__getitem__)[:k]

    sample, net, misses = build(n, rows, first, ell, b, cap, rng)
    stats['trials'] += 1
    stats['missed before repairs'] += misses
    for row in rows:
        stats['rows'] += 1
        prefix = set(first(row, width))
        if len(prefix & sample) >= cap:
            assert prefix & net
            stats['checked hits'] += 1
            if len(row) > width:
                stats['proper prefixes hit'] += 1
        elif len(row) >= width:
            stats['undersampled full prefixes'] += 1


def main():
    rng = Random(78491)
    for scaled in (False, True):
        stats = Counter()
        for n in (4, 15, 32, 127, 511, 1024, 1600):
            for _ in range(12):
                trial(n, scaled, rng, stats)
        assert stats['proper prefixes hit'] > 0
        if scaled:
            assert stats['missed before repairs'] > 0
            assert stats['undersampled full prefixes'] > 0
        print('scaled' if scaled else 'standard', dict(stats))


if __name__ == '__main__':
    main()
