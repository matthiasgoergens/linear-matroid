"""Check the weighted transfer inequality on every labelled four-element matroid."""
from collections import Counter
from itertools import product


def families(bits, sets, r):
    """Enumerate nonempty equicardinal families satisfying basis exchange."""
    candidates = [x for x in sets if x.bit_count() == r]
    for mask in range(1, 1 << len(candidates)):
        bases = {x for j, x in enumerate(candidates) if mask & (1 << j)}
        if all(any((b ^ i ^ j) in bases for j in bits if c & ~b & j)
               for b in bases for c in bases for i in bits if b & ~c & i):
            yield bases


def check():
    n = 4
    bits = [1 << i for i in range(n)]  # smaller bit = cheaper label
    sets = range(1 << n)
    stats = Counter()

    def sums(weights):
        return [sum(w for i, w in zip(bits, weights) if i & x) for x in sets]

    # Scale all prices of cuts and all fractional coordinates by n.
    for r in range(n + 1):
        grid = [(v, sums(v)) for v in product(range(n + 1), repeat=n)
                if sum(v) == n * r]
        for bases in families(bits, sets, r):
            stats['matroids'] += 1
            rank = [max((b & x).bit_count() for b in bases) for x in sets]
            for vector, c in grid:
                if any(c[x] > n * rank[x] for x in sets):
                    continue
                stats['points'] += 1
                tight = [x for x in sets if c[x] == n * rank[x]]
                face = [b for b in bases
                        if all((b & x).bit_count() == rank[x] for x in tight)]
                k = [max((b & x).bit_count() for b in face) for x in sets]
                arcs = [(i, j) for i in bits for j in bits if i > j
                        and all(not x & j or x & i for x in tight)]
                successors = [sum({j for i, j in arcs if i & z}) for z in sets]
                donor = sums([min(t, n-r) for t in vector])
                recipient = sums([min(n-t, r) for t in vector])
                profit = [n * k[x] - r * x.bit_count() for x in sets]
                best = 0
                for z, p in enumerate(successors):
                    a = z & ~p
                    q = p | sum(i for i in bits if i & a and k[p | i] > k[p])
                    score = donor[z] - recipient[p]
                    assert successors[q] & ~q == 0, (bases, vector, z, q)
                    assert profit[q] >= score, (bases, vector, z, q, score)
                    best = max(best, score)
                    stats['cuts'] += 1
                if all(t in (0, n) for t in vector):
                    stats['integral'] += 1
                    assert best == max(profit[x] for x in sets if not successors[x] & ~x)
    assert stats['matroids'] == 68
    print(stats)


def paths(m):
    """Compare Hall deficiency against an independent simple path partition DP."""
    from itertools import permutations
    full = (1 << m) - 1
    arcs = [(i, j) for i in range(m) for j in range(m) if i != j]

    def mask(seq):
        return sum(1 << k for k, e in enumerate(arcs) if e in seq)

    # Even and odd endpoints are respectively cheap and dear.
    activated = {mask({(i, j) for i, j in arcs if p[2*j+1] < p[2*i]})
                 for p in permutations(range(2*m))
                 if all(p[2*i] < p[2*i+1] for i in range(m))}
    all_paths = [(sum(1 << i for i in path), mask(set(zip(path, path[1:]))))
                 for size in range(1, m+1) for path in permutations(range(m), size)]

    def hall(graph):
        rows = [0]*m
        for k, (i, j) in enumerate(arcs):
            if graph >> k & 1:
                rows[i] |= 1 << j
        neighbours = [0]*(full+1)
        for x in range(1, full+1):
            neighbours[x] = neighbours[x & (x-1)] | rows[(x & -x).bit_length()-1]
        return max(x.bit_count() - y.bit_count() for x, y in enumerate(neighbours))

    values = [hall(g) for g in range(1 << len(arcs))]
    realized = {g & a for g in range(len(values)) for a in activated}
    for graph in range(len(values)):
        available = {vertices for vertices, edges in all_paths if not edges & ~graph}
        best = [0]
        for x in range(1, full+1):
            best.append(1 + min(best[x ^ v] for v in available if not v & ~x))
        assert min(values[graph & a] for a in activated) == best[full]
        if graph in realized:
            assert values[graph] == best[full]
    print(len(values), 'public graphs on', m, 'pairs passed')


if __name__ == '__main__':
    check()
    paths(4)
