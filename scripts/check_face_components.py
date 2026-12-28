"""Exhaust all four-label binary matroids, posets and two-block flags."""
from itertools import combinations, permutations, product
from collections import Counter
from check_exchange_components import binary, bits

E = 15
labels = tuple(bits(E))


def posets():
    for orientation in product((-1, 0, 1), repeat=6):
        arcs = {(i, j) if d == 1 else (j, i)
                for (i, j), d in zip(combinations(labels, 2), orientation) if d}
        if all((x, w) in arcs for x, y in arcs for z, w in arcs if y == z):
            yield arcs


def tables():
    for rank in range(5):
        for base in combinations(range(4), rank):
            for tail in product(range(1 << rank), repeat=4-rank):
                it = iter(tail)
                yield tuple(binary([1 << base.index(i) if i in base else next(it)
                                    for i in range(4)]))


def check():
    stats = Counter()
    ranks = set(tables())
    stats['rank tables'] = len(ranks)
    for arcs in posets():
        stats['posets'] += 1
        orders = [p for p in permutations(labels)
                  if all(p.index(x) < p.index(y) for x, y in arcs)]
        for rank in ranks:
            bases = [b for b in range(16) if b.bit_count() == rank[b] == rank[E]]
            # Preference lists for greedy with any forced decisions.
            prefs = [sorted(bases, key=lambda b: tuple(not b & i for i in p)) for p in orders]
            answers = {l[0] for l in prefs}
            swaps = set()
            for s in range(16):
                if any(s & y and not s & x for x, y in arcs):
                    continue
                available = [i for i in labels if not i & s and
                             all(s & x for x, y in arcs if y == i)]
                for i, j in permutations(available, 2):
                    if rank[s | i] + rank[s | j] > rank[s] + rank[s | i | j]:
                        swaps.add((i, j))
            exchanges = {b: {(i, j) for i in bits(b) for j in bits(E ^ b)
                             if b ^ i ^ j in bases} for b in bases}
            for f in range(1, E):
                face = {b for b in bases if (b & f).bit_count() == rank[f]}
                for b in answers:
                    assert (answers <= face) == all(f & i or not f & j
                                                    for i, j in exchanges[b] | swaps)
                    stats['prefix checks'] += 1
                if answers <= face:
                    stats["strict savings on exact splits"] += all(
                        any(f & i and not f & j for i, j in exchanges[b]-arcs) for b in face)
                    continue
                loss = max((l[0] & ~next(y for y in l if y in face)).bit_count() for l in prefs)
                charge = fixed = 4
                for b in face:
                    bad = [i | j for i, j in exchanges[b]-arcs if f & i and not f & j]
                    for c in range(1, 16):
                        k = c.bit_count()
                        if k < fixed and all(c & e for e in bad):
                            fixed = k
                        if k < charge and all(next(y for y in l if not (y ^ b) & c) in face
                                              for l in prefs):
                            charge = k
                assert loss <= charge <= fixed
                stats['nonexact splits'] += 1
                stats['strict savings on nonexact splits'] += charge < fixed
    print(stats)


if __name__ == '__main__':
    check()
