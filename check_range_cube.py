"""Test layer changes against all cut inequalities by exhaustive completion."""
from itertools import permutations
from random import Random


def greedy(order, columns):
    pivots, basis = [], 0
    for x in order:
        v = columns[x]
        for u in pivots:
            v = min(v, v ^ u)
        if v:
            pivots.append(v)
            basis |= 1 << x
    return basis


def check(columns, arcs, target):
    n = len(columns)
    labels = range(n)
    legal = {p: greedy(p, columns) for p in permutations(labels)
             if all(p.index(i) < p.index(j) for i, j in arcs)}
    edges = set()
    for p, g in legal.items():
        for j in range(n - 1):
            q = p[:j] + (p[j+1], p[j]) + p[j+2:]
            if q in legal and legal[q] != g:
                edges.add(g ^ legal[q])
    ranges = []
    for a in range(1 << n):
        counts = [(a & g).bit_count() for g in set(legal.values())]
        ranges.append(max(counts) - min(counts))

    levels = [0] * n
    for y in labels:
        levels[y] = max((levels[x] + 1 for x, z in arcs if y == z), default=0)
    total, largest = 0, 0
    for start in target(legal):
        p = start
        for j in range(max(levels) + 1):
            head = tuple(x for x in p if levels[x] < j)
            block = tuple(x for x in labels if levels[x] == j)
            tail = tuple(x for x in p if levels[x] > j)
            q = head + block + tail
            new = legal[q] & ~legal[p]
            assert all(x in block for x in labels if new >> x & 1)
            w = tuple(x for x in block if new >> x & 1)
            d = len(w)
            if d:
                total += 1
                largest = max(largest, d)
                cube = []
                for s in range(1 << d):
                    pick = tuple(x for i, x in enumerate(w) if s >> i & 1)
                    order = head + pick + tuple(x for x in p if x not in head + pick)
                    g = legal[order]
                    assert g & ~legal[p] == sum(1 << x for x in pick)
                    cube.append(g)
                moves = []
                for s, g in enumerate(cube):
                    for i in range(d):
                        if not s >> i & 1:
                            e = g ^ cube[s | (1 << i)]
                            assert e in edges and e.bit_count() == 2
                            moves.append(e)
                for a, r in enumerate(ranges):
                    crossing = sum((a & e).bit_count() == 1 for e in moves)
                    assert crossing**2 <= d * r**2 * 4**(d-1)
            p = q
    return total, largest


if __name__ == '__main__':
    rng = Random(1259)
    tests = [check([1, 2, 4, 8] * 2, [], lambda _: [(4, 5, 6, 7, 0, 1, 2, 3)])]
    for _ in range(120):
        cols = [rng.randrange(8) for _ in range(6)]
        arcs = [(i, j) for i in range(6) for j in range(i+1, 6) if rng.randrange(4) == 0]
        tests.append(check(cols, arcs, lambda orders: orders))
    print(sum(t for t, _ in tests), 'nonempty cubes, maximum dimension',
          max(d for _, d in tests))
