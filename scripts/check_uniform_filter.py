"""Exhaustively check the prefix mask with all chain tests available.

Run with python3 scripts/check_uniform_filter.py. Labels are single bits.
"""
from collections import Counter, defaultdict
from itertools import permutations, product

from check_span_forecast import bits, matroids


def check_basis(n, rank, basis, stats):
    elements = tuple(bits((1 << n) - 1))
    # Loops have no partner and never enter the filter.
    outside = [x for x in elements if not x & basis and rank[x]]
    rows = tuple(bits(basis))
    options = [[w for w in rows if rank[basis ^ w ^ x] == rank[-1]]
               for x in outside]
    # Decode without using the true order. Reject all ambiguous histograms.
    decoding = {}
    for assignment in product(*options):
        counts = tuple(assignment.count(w) for w in rows)
        decoding[counts] = None if counts in decoding else assignment

    for order in permutations(elements):
        pos = {x: i for i, x in enumerate(order)}
        actual = tuple(max(ws, key=pos.get) for ws in options)
        counts = tuple(actual.count(w) for w in rows)
        assert decoding[counts] == actual
        groups = defaultdict(list)
        for x, w in zip(outside, decoding[counts]):
            groups[w].append(x)
        bad = {x for x, w in zip(outside, actual) if pos[x] < pos[w]}
        for subset in range(1 << n):
            chain = [c for c in order if c & subset]
            upper = {x: next((i for i, c in enumerate(chain)
                              if pos[c] >= pos[x]), n) for x in outside}
            core = set()
            reconstructed = set()
            for w, group in groups.items():
                j = sum(pos[c] <= pos[w] for c in chain)
                take = 0
                for x in group:
                    keep = bool(j and pos[x] <= pos[chain[j - 1]])
                    assert keep == (upper[x] < len(chain)
                                    and pos[chain[upper[x]]] <= pos[w])
                    if keep:
                        core.add(x)
                        take += 1
                    elif x in bad:
                        assert not x & subset
                        assert not any(pos[x] < pos[c] <= pos[w] for c in chain)
                        stats['missed'] += 1
                reconstructed.update(sorted(group, key=upper.get)[:take])
            assert reconstructed == core <= bad
            stats['cases'] += 1
            stats['kept'] += len(core)


def main():
    stats = Counter()
    for n in range(5):
        for rank in matroids(n):
            stats['matroids'] += 1
            for basis, r in enumerate(rank):
                if r == rank[-1] == basis.bit_count():
                    stats['bases'] += 1
                    check_basis(n, rank, basis, stats)
    print(dict(stats))


if __name__ == '__main__':
    main()
