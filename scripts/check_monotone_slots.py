"""Finite checks of the prefix codes for packets with monotone occurrence slots."""
from bisect import bisect_right
from collections import Counter
from random import Random


def layout(rng, sizes):
    # At each occurrence number the next rank is predetermined. Only emit
    # it after that rank's previous occurrence has appeared.
    rows = [[j for j, b in enumerate(sizes) if b > u]
            for u in range(max(sizes))]
    next_rank = [0] * len(rows)
    used = [0] * len(sizes)
    word = []
    for _ in range(sum(sizes)):
        choices = [(u, row[c]) for u, (row, c) in enumerate(zip(rows, next_rank))
                   if c < len(row) and used[row[c]] == u]
        u, j = rng.choice(choices)
        word.append(j)
        next_rank[u] += 1
        used[j] += 1
    return word


def check(rng, word, ranks, edges, stats, monotone=True):
    k = len(ranks)
    width = (k-1).bit_length()
    slots = [[] for _ in ranks]
    for p, j in enumerate(word):
        slots[j].append(p)
    for u in range(max(map(len, slots))):
        row = [ps[u] for ps in slots if len(ps) > u]
        if monotone:
            assert row == sorted(row)
    by_size = {b: [j for j in range(k) if len(slots[j]) == b]
               for b in set(map(len, slots))}

    switches = {}
    for b, js in by_size.items():
        switches[b] = max(sum((slots[a][u] < y) != (slots[c][u] < y)
                              for a, c in zip(js, js[1:]))
                          for u in range(b) for y in range(len(word)+1))

    def actual(x):
        i, u = x
        return slots[ranks[i]][u]

    incident = [[] for _ in ranks]
    for x, y in edges:
        assert x[0] != y[0]
        incident[x[0]].append((x[1], actual(y)))
        incident[y[0]].append((y[1], actual(x)))

    bounds = {}
    for i, j in enumerate(ranks):
        size = len(slots[j])
        for depth in range(width+1):
            shift = width-depth
            prefix = j >> shift
            candidates = [q for q in by_size[size] if q >> shift == prefix]
            cols = list(zip(*(slots[q] for q in candidates)))
            lo, hi = list(map(min, cols)), list(map(max, cols))
            if all(not lo[u] <= p <= hi[u] for u, p in incident[i]):
                # The decoder only needs the prefix and size for this packet.
                for u in range(size):
                    bounds[i, u] = lo[u], hi[u]
                break
            # An excluded shorter prefix is recoverable from a witness
            # occurrence and the destination slot, even with missing ranks.
            u, p = next((u, p) for u, p in incident[i] if lo[u] <= p <= hi[u])
            js = by_size[size]
            bad = {q >> shift for q in js if slots[q][u] == p}
            bad.update(a >> shift for a, b in zip(js, js[1:])
                       if a >> shift == b >> shift and
                       (slots[a][u] < p) != (slots[b][u] < p))
            assert prefix in bad and len(bad) <= 1+switches[size]
            if monotone:
                assert len(bad) == 1
            stats['witnesses'] += 1
        else:
            raise AssertionError('A full rank should exclude every other label')

    for x, y in edges:
        a, b = bounds[x]
        c, d = bounds[y]
        assert a <= actual(x) <= b and c <= actual(y) <= d
        assert a != c and (a < c) == (actual(x) < actual(y))
        if max(a, c) < min(b, d):
            stats['overlapping hulls'] += 1
        stats['comparisons'] += 1

    # Shifted counts have h+1 bits. Check every stopping depth, including
    # zero, and every size class against a single public set of anchor ranks.
    h = (len(word).bit_length()-1)//2
    anchors = sorted(rng.choices(range(len(word)), k=1 << h))
    offset = rng.randrange(1 << h)
    counts = [bisect_right(anchors, p) + offset for p in range(len(word))]
    for t in range(h+2):
        for size, indices in by_size.items():
            vectors = [tuple(counts[p] >> (h+1-t) for p in slots[j])
                       for j in indices]
            if monotone:
                assert all(all(x <= y for x, y in zip(a, b))
                           for a, b in zip(vectors, vectors[1:]))
            assert len(set(vectors)) <= 1 + switches[size]*size*((1 << t)-1)
            stats['path bounds'] += 1
    stats['trials'] += 1


if __name__ == '__main__':
    rng = Random(2431)
    stats = Counter()
    # Endpoints at slots 0 and 7 yield intersecting hulls [0,5] and [2,7].
    check(rng, [0, 1, 0, 2, 1, 3, 2, 3], list(range(4)), [((0, 0), (3, 1))], stats)
    assert stats['overlapping hulls'] == 1
    for _ in range(2000):
        k = rng.randrange(3, 32)
        sizes = [rng.randrange(1, 6) for _ in range(k)]
        sizes[0], sizes[1] = 1, 3
        ranks = rng.sample(range(k), k)
        by_rank = [sizes[ranks.index(j)] for j in range(k)]
        edges = []
        for _ in range(rng.randrange(4*k+1)):
            i, j = rng.sample(range(k), 2)
            edges.append(((i, rng.randrange(sizes[i])), (j, rng.randrange(sizes[j]))))
        word = layout(rng, by_rank)
        check(rng, word, ranks, edges, stats)
        rng.shuffle(word)
        check(rng, word, ranks, edges, stats, monotone=False)
    print(dict(stats))
