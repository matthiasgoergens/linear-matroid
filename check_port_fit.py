"""Check all within-bucket permutations against direct minimisation of port bits."""
from itertools import permutations, product
from random import Random
from check_port_sorting import rank, proxy
from port_fit import fit


def greedy(order, r):
    s = set()
    for x in order:
        if r(s | {x}) > len(s):
            s.add(x)
    return s


def check(cols, buckets, B):
    r = lambda s: rank(cols[x] for x in s)
    d, layout = fit(r, B, buckets)
    assert sorted(layout) == list(range(len(cols)))
    cache = {}
    def relaxed(s):
        key = frozenset(s)
        if key not in cache:
            cache[key] = proxy(cols, layout, s)
        return cache[key]
    count = worst = peak = 0
    for parts in product(*(permutations(b) for b in buckets)):
        order = sum(parts, ())
        output = greedy(order, relaxed)
        worst = max(worst, len(output-B))
        s = set()
        for x in order:
            s.add(x)
            peak = max(peak, r(s)-len(s & B))
        count += 1
    assert d == worst == peak, (cols, B, buckets, d, layout, worst, peak)
    return count


if __name__ == '__main__':
    rng = Random(753)
    total = 0
    for _ in range(800):
        n = rng.randrange(1,10)
        h = rng.randrange(1,n+1)
        cols = [rng.randrange(1,1<<h) for _ in range(n)]
        xs = list(range(n))
        rng.shuffle(xs)
        B = greedy(xs,lambda s: rank(cols[x] for x in s))
        rng.shuffle(xs)
        buckets = []
        while xs:
            k = rng.randrange(1,4)
            buckets.append(xs[:k])
            xs = xs[k:]
        total += check(cols,buckets,B)
    print(total,'orders checked on 800 binary instances')
