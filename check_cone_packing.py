"""Test simultaneous cone packing after path halving.

Only preparation reads true ranks (the integer IDs). Queries use the
public levels, images and learned reachability relation. The set Y can
be arbitrary, including a set that is not an ideal of the learned order.
"""
from collections import Counter
from itertools import combinations
from random import Random

from check_band_sweep import ball, closure
from check_path_halving import prepare


def augment(n, edges):
    paths, A, B, known = prepare(n, edges)
    vertices = set(range(n))
    for i in A:
        low = [set() for _ in vertices]
        for z, row in enumerate(paths):
            for y, level in row.items():
                if level <= i:
                    low[z].add(y)
                    low[y].add(z)
        # Same-image comparisons are in prepare. Request both directions
        # of mixed images by letting every vertex serve as the A source.
        for u in vertices:
            a = A[i][u]
            if a is None:
                continue
            for v in ball(low, u, vertices, 4):
                b = B[i][v]
                if b is not None:
                    known[min(a, b)].add(max(a, b))
    P = closure(known)
    assert all(u <= v for u in vertices for v in P[u])
    return paths, A, B, P


def check(prep, Y, rows, stats):
    paths, A, B, P = prep
    cones = {z: paths[z].keys() & Y for z in rows if paths[z].keys() & Y}
    h = {z: max(paths[z][y] for y in c) for z, c in cones.items()}
    representative = {}
    for z, c in cones.items():
        i = h[z]
        contacts = {w for w, d in cones.items() if h[w] >= i and c & d}
        early = {w for w in contacts if any(paths[w][y] <= i for y in c & cones[w])}
        assert z in early
        candidates = {A[i][w] for w in early}
        assert None not in candidates
        candidates.update(B[i][y] for y in c if B[i][y] is not None)
        assert all(a in P[b] or b in P[a] for a, b in combinations(candidates, 2))
        # The greatest candidate is the unique one reached from all the others.
        t, = (v for v in candidates if all(v in P[u] for u in candidates))
        assert P[t] & Y
        assert all(t in P[w] for w in contacts)
        representative[z] = t
        stats['representatives'] += 1
        stats['high-only contacts'] += len(contacts - early)
        stats['outside Y'] += t not in Y

    packed, covered, tests = [], set(), set()
    for z in sorted(cones, key=h.get):
        if cones[z].isdisjoint(covered):
            packed.append(z)
            covered.update(cones[z])
            tests.add(representative[z])
    assert all(cones[z].isdisjoint(cones[w]) for z, w in combinations(packed, 2))
    assert all(P[z] & tests for z in cones)
    assert len(tests) <= len(packed)
    stats['queries'] += 1


def main():
    rng = Random(2189)
    stats = Counter()
    for _ in range(48):
        n = rng.randrange(33, 132)
        edges = {tuple(sorted(rng.sample(range(n), 2))) for _ in range(2*n)}
        if rng.randrange(2):
            edges.update((u, u+1) for u in range(n-1) if rng.random() < .85)
        for E in (edges, {(n-1-v, n-1-u) for u, v in edges}):
            prep = augment(n, E)
            for _ in range(12):
                Y = set(rng.sample(range(n), rng.randrange(n+1)))
                rows = rng.sample(range(n), rng.randrange(n+1))
                check(prep, Y, rows, stats)
    assert stats['high-only contacts'] and stats['outside Y']
    print(dict(stats))


if __name__ == '__main__':
    main()
