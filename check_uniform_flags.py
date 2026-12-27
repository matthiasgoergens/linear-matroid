"""Exhaust uniform-slice chains and compatible bases on binary [I3 | A]."""
from itertools import product
from math import lcm

from check_loser_cover import orders, ranks

N = 6
K = lcm(*range(1, N + 1))
grid = sorted({(K*a//min(a,b), K*b//min(a,b))
               for a in range(1, N+1) for b in range(1, N+1)})
sets = range(1 << N)
whole = len(sets)-1
size = int.bit_count


def subsets(mask):
    s = mask
    yield s
    while s:
        s = (s-1) & mask
        yield s


def check(r):
    succ = [[] for _ in sets]
    for s in sets:
        for x in subsets(s ^ whole):
            a = r[s | x] - r[s]
            if x and all(r[s | y] == r[s] + min(a, size(y)) for y in subsets(x)):
                succ[s].append(s | x)

    def flags(s):
        if s == whole:
            yield (whole,)
        for t in succ[s]:
            for chain in flags(t):
                yield (s, *chain)

    phi = [[v*(size(x)-r[x])-u*r[x] for u, v in grid] for x in sets]
    best = list(map(max, zip(*phi)))
    cost = [min(m-p for m, p in zip(best, row)) for row in phi]
    cost[0] = cost[whole] = 0
    c, public = min((max(cost[x] for x in path), path) for path in flags(0))
    bases = [x for x in sets if size(x) == r[x] == r[-1]]
    defect = {g: [r[x]-size(g & x) for x in sets] for g in bases}
    extra = {g: max(K*defect[g][x] + max(v-m for v, m in zip(phi[x], best))
                    for x in sets) for g in bases}
    for g in bases:
        assert K*max(defect[g][x] for x in public) <= c + extra[g]
    count = 0
    for path in flags(0):
        pairs = list(zip(path, path[1:]))
        upper = [sum(max(0, phi[t][j]-phi[s][j]) for s, t in pairs)
                 for j in range(len(grid))]
        h = max((min(v-p for v, p in zip(upper, phi[x])) for x in path[1:-1]), default=0)
        assert c <= h and max(v-m for v, m in zip(upper, best)) <= 2*h, (path, c, h, upper, best, cost)
        for g in bases:
            shortage = sum(max(0, defect[g][t]-defect[g][s]) for s, t in pairs)
            assert extra[g] <= 2*h + K*shortage
        count += 1
    for order, path in orders:
        g = sum(x for x,s in zip(order,path) if r[s] > r[s^x])
        current = 0
        for s,t in zip(public,public[1:]):
            block = [x for x in order if x & (s ^ t)]
            # Listing by ID within winners and losers forgets their internal order.
            split = r[t]-r[s]
            for x in sorted(block[:split]) + sorted(block[split:]):
                current |= x
                assert K*defect[g][current] <= 2*(c+extra[g])
    return count


if __name__ == '__main__':
    count = sum(check(ranks((1, 2, 4) + a)) for a in product(range(8), repeat=3))
    print("512 matrices,", count, "uniform chains and 368640 orders checked")
