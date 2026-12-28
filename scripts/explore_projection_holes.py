"""Check the pair-threshold reduction by direct greedy runs on every release.

Run with python3 scripts/explore_projection_holes.py. A bit for x represents both x
and its parallel copy in the rank oracle. All other labels have private bits.
"""
from itertools import combinations, permutations
from random import Random


def check(n, targets, triples, order):
    # Original labels 0,...,n-1, with one extra label per distinct sum.
    sums = sorted({sum(e) for e in triples})
    tags = {s: n + i for i, s in enumerate(sums)}
    v = n + len(tags)
    holes = {sum(1 << i for i in (*e, tags[sum(e)])) for e in triples}
    assert len(holes) == len(triples)
    assert all((a & b).bit_count() <= 2 for a, b in combinations(holes, 2))

    # CA precedes all copies. CB belongs to the reference basis.
    ca = list(range(v, v + 4))
    cb = list(range(v + 4, v + 8))
    outside = ca + list(reversed(order)) + list(tags.values())
    rows = list(range(v)) + cb
    ground = (1 << (v + 8)) - 1

    def rank(mask):
        # Duality after identifying parallel labels.
        rest = ground ^ mask
        r = min(rest.bit_count(), 4) - (rest in holes)
        return mask.bit_count() - 4 + r

    basis = sum(1 << i for i in rows)
    assert rank(basis) == rank(sum(1 << i for i in outside)) == v + 4
    seen = count = 0
    for size in range(5):
        for released in combinations(rows, size):
            count += 1
            prefix = basis ^ sum(1 << i for i in released)
            old = rank(prefix)
            for i in outside:
                prefix |= 1 << i
                new = rank(prefix)
                if new > old:
                    seen |= 1 << i
                old = new
            assert old == v + 4

    pos = {i: j for j, i in enumerate(order)}
    expected = {x for x, u, w in triples if max(pos[u], pos[w]) < pos[x]}
    got = {x for x in targets if seen & (1 << x)}
    assert expected == got, (triples, order, expected, got)
    # Stronger check including the keys, tags and generic labels.
    winners = {max(e, key=pos.get) for e in triples}
    assert seen == sum(1 << i for i in winners.union(ca))
    return count


def cases():
    for m, k in [(1, 3), (2, 2), (2, 3)]:
        targets = range(m)
        edges = [(x, u, w) for x in targets for u, w in combinations(range(m, m+k), 2)]
        for size in range(len(edges) + 1):
            for triples in combinations(edges, size):
                for order in permutations(range(m+k)):
                    yield m+k, targets, triples, order
    rng = Random(297)
    for _ in range(100):
        targets = range(3)
        edges = [(x, u, w) for x in targets for u, w in combinations(range(3, 7), 2)]
        yield 7, targets, rng.sample(edges, rng.randint(0, len(edges))), rng.sample(range(7), 7)


if __name__ == '__main__':
    runs = 0
    for instances, case in enumerate(cases(), 1):
        runs += check(*case)
    print(f'{instances} instances, {runs} releases passed')
