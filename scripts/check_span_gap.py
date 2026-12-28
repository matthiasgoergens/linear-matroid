"""Independent small checks for SPAN_GAP.md. Standard library only."""
from functools import cache
from itertools import product


def graph(k):
    words = list(product(range(5), repeat=k))

    def edge(a, b):
        return next(((x-y) % 5 in (1, 4) for x, y in zip(a, b) if x != y), False)

    return [sum(1 << j for j, b in enumerate(words) if edge(a, b)) for a in words]


def alpha(g):
    @cache
    def best(s):
        if not s:
            return 0
        bit = s & -s
        return max(best(s ^ bit), 1 + best((s ^ bit) & ~g[bit.bit_length()-1]))
    return best((1 << len(g))-1)


def brute(g):
    # Run every order by subset DP on the doubled ground set.
    n = len(g)
    pairs = [(1 << i) | (1 << (i+n)) for i in range(n)]
    rows = [(1 << i) | sum(p for j, p in enumerate(pairs) if nbr >> j & 1)
            for i, nbr in enumerate(g)]
    cost = [0] * (1 << (2*n))
    for s in range(1, len(cost)):
        for j in range(2*n):
            if s >> j & 1:
                before = s ^ (1 << j)
                gain = not (pairs[j % n] & before) and any(
                    row >> j & 1 and row & s == row for row in rows)
                cost[s] = max(cost[s], cost[before] + gain)
    return cost[-1]


if __name__ == '__main__':
    for k in range(3):
        g = graph(k)
        a = alpha(g)
        assert a == 2**k
        if k < 2:
            assert brute(g) == a
        print(f'{len(g)} vertices, independence number {a}')
