"""Exhaust the local hash experiment and test simultaneous peeling.

Plain extrema stand in for the shared set-maxima primitive.
"""
from itertools import product
from random import Random


def reports(edges, b, rng, reverse):
    buckets = {}
    for x, y in edges:
        vertex = y if reverse else x
        buckets.setdefault((vertex, rng.randrange(b*b)), []).append((x, y))
    for group in buckets.values():
        x, y = min(group) if reverse else max(group, key=lambda e: e[1])
        if x < y:
            yield x, y


def solve(edges, rng):
    found = set()
    b = 1
    while edges:
        reported = set(reports(edges, b, rng, False)) | set(reports(edges, b, rng, True))
        found.update(reported)
        remaining = edges - reported
        rows, cols = {}, {}
        for x, y in remaining:
            rows[x] = max(rows.get(x, y), y)
            cols[y] = min(cols.get(y, x), x)
        previous = len(edges)
        edges = {(x, y) for x, y in remaining if rows[x] > x and cols[y] < y}
        assert len(edges) < previous
        b *= 2
    return found


def test():
    for b in range(1, 5):
        for t in range(5):
            collisions = sum(len(set(h)) < t for h in product(range(b*b), repeat=t))
            assert b * collisions <= t * (b*b)**t
    rng = Random(337)
    pairs = [(x, y) for x in range(5) for y in range(x)]
    for choices in product(range(3), repeat=len(pairs)):
        edges = {(x, y) if c == 1 else (y, x)
                 for (x, y), c in zip(pairs, choices) if c}
        assert solve(edges, rng) == {(x, y) for x, y in edges if x < y}
    for _ in range(100):
        edges = {(x, y) for x in range(60) for y in range(60) if x != y and rng.randrange(2)}
        assert solve(edges, rng) == {(x, y) for x, y in edges if x < y}
    print("Local bounds, 59049 partial orientations and 100 dense cases passed")


if __name__ == '__main__':
    test()
