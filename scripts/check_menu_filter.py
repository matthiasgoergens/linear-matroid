"""Reference implementation. Rows are integer bit masks. Only less sees keys."""
from functools import cmp_to_key
from itertools import combinations, permutations
from random import Random


def split(rows, cols):
    groups = [rows]
    for x in cols:
        parts = []
        for g in groups:
            a = [r for r in g if r >> x & 1]
            b = [r for r in g if not (r >> x & 1)]
            parts.extend(h for h in (a, b) if h)
        if len(parts) > len(groups):
            yield x
        groups = parts


def filtered(rows, labels, sampled_splits, less):
    # Pairs not separated by the sample force retention of every difference.
    pairs = [a ^ b for a, b in combinations(rows, 2)]
    remaining = 0
    thresholds = {}
    for bits in pairs:
        for z in sampled_splits:
            if bits >> z & 1:
                thresholds[z] = thresholds.get(z, 0) | bits
                break
        else:
            remaining |= bits
    kept = []
    for x in labels:
        if remaining >> x & 1:
            kept.append(x)
            continue
        for z in reversed(sampled_splits):
            if thresholds.get(z, 0) >> x & 1:
                if x == z or less(x, z):
                    kept.append(x)
                break
    return kept


def solve(rows, labels, less, rng):
    if len(labels) <= 1:
        return list(split(rows, labels))
    sample = [x for x in labels if rng.randrange(2)]
    keys = solve(rows, sample, less, rng)
    kept = filtered(rows, labels, keys, less)
    kept.sort(key=cmp_to_key(lambda x, y: -1 if less(x, y) else 1))
    return list(split(rows, kept))


def check(rows, order, exhaustive):
    labels = list(range(len(order)))
    pos = {x: i for i, x in enumerate(order)}

    def less(x, y):
        return pos[x] < pos[y]

    def direct(xs):
        hits = set()
        for a, b in combinations(rows, 2):
            for x in xs:
                if (a ^ b) >> x & 1:
                    hits.add(x)
                    break
        return [x for x in xs if x in hits]

    target = direct(order)
    assert solve(rows, labels, less, rng) == target
    if exhaustive:
        total = 0
        for mask in range(1 << len(order)):
            sample = [x for x in order if mask >> x & 1]
            keys = direct(sample)
            kept = filtered(rows, labels, keys, less)
            assert set(target) <= set(kept)
            assert set(sample).intersection(kept) == set(keys)
            total += len(kept) - 2 * len(keys)
        assert total == 0


if __name__ == '__main__':
    rng = Random(719)
    for order in permutations(range(5)):
        for rows in ([0, 1, 2, 4, 8, 16], [3, 5, 24, 24], [0, 7, 25, 30]):
            check(rows, order, True)
    for _ in range(1000):
        n = rng.randrange(2, 50)
        check([rng.getrandbits(n) for _ in range(rng.randrange(1, 30))],
              rng.sample(range(n), n), False)
    k = 6
    rows = [i | (1 << (k+i)) for i in range(1 << k)]
    assert len(list(split(rows, range(k + (1 << k))))) == k
    assert len(list(split(rows, range(k, k + (1 << k))))) == (1 << k) - 1
    print('360 order/menu cases × 32 samples, 1000 random tables, 6 vs 63 splits')
