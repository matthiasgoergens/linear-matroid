"""Check every cut and every flip-stable cut of small block partitions."""
from itertools import product
from random import Random
from check_batch_repair import vamos
from check_boundary import greedy


def check(rank, cells):
    sets = [frozenset().union(*(a for a, bit in zip(cells, bits) if bit))
            for bits in product(range(2), repeat=len(cells))]
    e = sets[-1]
    r = {a: rank(set(a)) for a in sets}
    cut = {a: r[a]+r[e-a]-r[e] for a in sets}
    k = max(cut.values())

    def residual(t):
        side = [a for a in cells if a <= t]
        z = e-t
        u = sum(r[z|a]-r[z] for a in side) - (r[e]-r[z])
        v = r[t]-sum(r[t]-r[t-a] for a in side)
        parts = [a for a in sets if a <= t]
        c = max(r[z|a]+r[e-a]-r[z]-r[e] for a in parts)
        d = max(r[a]+r[t-a]-r[t] for a in parts)
        assert 0 <= c <= u and 0 <= d <= v and u+v <= cut[t]
        return c, d

    results = {}
    for a in sets:
        if any(cut[a^x] > cut[a] for x in cells):
            continue
        c, d = residual(a)
        g, h = residual(e-a)
        if cut[a] == k:
            assert max(c,g)+max(d,h) <= k
            results[a] = (c,d,g,h)
    return k, results


if __name__ == '__main__':
    # Two triples, rank one and rank two.
    single = [frozenset([i]) for i in range(6)]
    rank = lambda s: min(1,len(s & {0,1,2}))+min(2,len(s & {3,4,5}))
    k, res = check(rank,single)
    assert k == 2 and res[frozenset([0,3])] == (0,0,1,1)
    rng = Random(86421)
    for trial in range(500):
        n = 8 if trial%2 else rng.randrange(3,11)
        cols = [rng.getrandbits(n//2) for _ in range(n)]
        rank = vamos if trial%2 else lambda s: len(greedy(cols, (), s))
        cells = [frozenset([i]) for i in range(n)]
        count = rng.randint(1,min(n,8))
        while len(cells) > count:
            a = cells.pop(rng.randrange(len(cells)))
            i = rng.randrange(len(cells))
            cells[i] |= a
        check(rank,cells)
    print('Sharp example and all cuts on 500 binary and Vamos partitions passed')
