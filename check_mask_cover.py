"""Enumerate independent mask alternatives and weighted scans exactly."""
from itertools import permutations, product
from collections import Counter


def scan(masks, tape):
    # First two vertices are rows, the next three are keys.
    kept_keys = removed = victims = 0
    for v in tape:
        if v < 2:
            if masks[v] & kept_keys:
                victims += 1
            else:
                removed |= masks[v]
        elif not (removed & (1 << (v - 2))):
            kept_keys |= 1 << (v - 2)
    assert kept_keys == 7 ^ removed
    return removed, victims


def check(j):
    # Each row draws uniformly from an arbitrary pair of masks, with
    # repetition. All masks are realisable with the keys before both rows.
    tapes = Counter(tuple(dict.fromkeys(t)) for t in permutations(
        [0, 1] + list(range(2, 5)) * j))
    laws = [(a, b) for a in range(8) for b in range(a, 8)]
    hist = {}
    for pair in product(range(8), repeat=2):
        counts = Counter()
        for tape, count in tapes.items():
            counts[scan(pair, tape)] += count
        hist[pair] = counts
    for rows in product(laws, repeat=2):
        dist = Counter()
        for pair in product(*rows):
            dist.update(hist[pair])
        total = sum(dist.values())
        cost = sum(k.bit_count()*cnt for (k, _), cnt in dist.items())
        assert j*cost == sum(v*cnt for (_, v), cnt in dist.items())
        # Loss in half units across both rows.
        def loss(k, h=7):
            return sum(bool(a & ~k) and not (a & ~h) for r in rows for a in r)
        residual = sum(loss(k)*cnt for (k, _), cnt in dist.items())
        opt = min(2*j*h.bit_count() + loss(h) for h in range(8))
        assert 2*j*cost <= total*opt
        assert residual <= 2*(j+1)*cost
        for h in range(8):
            local = sum(loss(k, h)*cnt for (k, _), cnt in dist.items())
            paid = sum((k & h).bit_count()*cnt for (k, _), cnt in dist.items())
            assert local <= 2*(j+1)*paid
    print(f'j={j}: {len(laws)**2} pairs of laws, {len(tapes)} first-visit orders passed')


if __name__ == '__main__':
    for ratio in [1, 2]:
        check(ratio)
