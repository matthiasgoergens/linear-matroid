"""Exhaustive check of the opposite-coin bound on small bipartite graphs.

Enumerate all maximum matchings, minimum covers and ways to assign each
edge to a covering endpoint. A vertex subset is an integer bit mask.
"""
from collections import Counter
from itertools import product


def matchings(edges):
    if not edges:
        yield ()
        return
    e, *rest = edges
    yield from matchings(rest)
    for tail in matchings([f for f in rest if not f & e]):
        yield (e,) + tail


def audit(left, right, edges):
    masks = range(1 << (left + right))
    packs = list(matchings(edges))
    rank = max(map(len, packs))
    covers = [c for c in masks if all(c & e for e in edges)]
    assert min(map(int.bit_count, covers)) == rank
    cases = tight = 0
    for pack in packs:
        if len(pack) != rank:
            continue
        draws = [s for s in masks if all((s & e).bit_count() == 1 for e in pack)]
        assert len(draws) == 1 << (left + right - rank)
        # Each side separately is a uniform subset.
        for offset, size in ((0, left), (left, right)):
            freq = Counter((s >> offset) % (1 << size) for s in draws)
            assert len(freq) == 1 << size and len(set(freq.values())) == 1
        live = [[i for i, e in enumerate(edges) if s & e == e] for s in draws]
        best = [max(len(p) for p in packs if all(s & e == e for e in p))
                for s in draws]
        for c in covers:
            if c.bit_count() != rank:
                continue
            options = [[v for v in range(left + right) if e & c & (1 << v)]
                       for e in edges]
            for owner in product(*options):
                hits = [len({owner[i] for i in active}) for active in live]
                assert all(b <= h for b, h in zip(best, hits))
                assert 8 * sum(hits) <= len(edges) * len(draws)
                cases += 1
                tight += (8 * sum(best) == len(edges) * len(draws))
    assert cases
    if left == 1 and right in (2, 3) and len(edges) == right:
        assert tight == cases  # The two stars attain the bound.
    return cases, tight


if __name__ == '__main__':
    graphs = cases = tight = 0
    for left, right in product(range(4), repeat=2):
        pairs = [(1 << a) | (1 << (left + b))
                 for a in range(left) for b in range(right)]
        for bits in product((False, True), repeat=len(pairs)):
            edges = [e for e, take in zip(pairs, bits) if take]
            checked, equal = audit(left, right, edges)
            graphs += 1
            cases += checked
            if edges:
                tight += equal
    print(f'{graphs} graphs, {cases} choices, {tight} nonempty equality cases '
          '(including both K1,2 and K1,3).')
