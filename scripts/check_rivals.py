"""Exact common-density and integrated competition on small nested systems."""
from itertools import combinations, permutations
from math import factorial


def systems(n):
    if n == 0:
        yield ()
    for size in range(2, n+1):
        for tail in systems(n-size):
            for gain in range(1, size):
                yield ((size, gain),) + tail


def ranks(bins):
    result = []
    for mask in range(1 << sum(s for s, _ in bins)):
        value = cap = 0
        for size, gain in bins:
            cap += gain
            value = min(cap, value + (mask % (1 << size)).bit_count())
            mask >>= size
        result.append(value)
    return result


def scores(n, rank, weights):
    table = [[0]*n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        a, b = 1 << i, 1 << j
        for m, r in enumerate(rank):
            if not m & (a | b):
                d = rank[m | a] + rank[m | b] - r - rank[m | a | b]
                assert d in (0, 1)
                table[i][j] += weights[m.bit_count()] * d
        table[j][i] = table[i][j]
    return table


def decode(q):
    groups = {tuple(sorted([i] + [j for j, x in enumerate(row) if x == max(row)]))
              for i, row in enumerate(q)}
    def fits(order):
        return all(q[i][k] < min(q[i][j], q[j][k])
                   for i, j, k in combinations([g[0] for g in order], 3))
    return {order for order in permutations(groups) if fits(order)}


if __name__ == '__main__':
    count = 0
    for n in range(2, 11):
        for bins in systems(n):
            rank = ranks(bins)
            start, groups = 0, []
            for size, _ in bins:
                groups.append(tuple(range(start, start+size)))
                start += size
            for weights in ([1]*(n-1), [factorial(t)*factorial(n-2-t) for t in range(n-1)]):
                q = scores(n, rank, weights)
                assert decode(q) == {tuple(groups), tuple(reversed(groups))}, bins
                count += 1
    print(count, 'score tables checked')
