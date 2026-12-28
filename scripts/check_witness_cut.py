"""Independent checks for WITNESS_CUT.md. Run with python3 scripts/check_witness_cut.py."""
from random import Random


def expanded_matching(A, B, r, k):
    # Left indices: first rows, then d twins. Right: last rows, then c twins.
    adj = [[] for _ in range(r + k*len(A))]
    for y, (a, b) in enumerate(zip(A, B)):
        twins = range(r+k*y, r+k*(y+1))
        for i in range(r):
            if a >> i & 1:
                adj[i].extend(twins)
        for d in twins:
            adj[d].extend(twins)
            adj[d].extend(i for i in range(r) if b >> i & 1)
    mate = {}

    def augment(u, seen):
        for v in adj[u]:
            if v in seen:
                continue
            seen.add(v)
            if v not in mate or augment(mate[v], seen):
                mate[v] = u
                return True
        return False

    return sum(augment(u, set()) for u in range(len(adj)))


def check_cut():
    rng = Random(621)
    for _ in range(2000):
        r, m, k = rng.randrange(5), rng.randrange(5), rng.randint(1, 4)
        masks = range(1 << r)
        A, B = [[rng.choice(masks) for _ in range(m)] for _ in range(2)]
        opt = min(l.bit_count() + t.bit_count() +
                  k*sum(bool(a & ~l and b & ~t) for a, b in zip(A, B))
                  for l in masks for t in masks)
        assert expanded_matching(A, B, r, k) == k*m + opt


def greedy(columns):
    pivots = {}
    for i, v in enumerate(columns):
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
            yield i


def check_family(a):
    r = 5*a-1
    h = [1 << i for i in range(r)]
    e, g, f = h[:3*a], h[3*a:4*a], h[4*a:]
    y0 = sum(e+g)
    y = [y0] + [y0 ^ x for x in f]
    z, w = g[:], e[1:]
    assert list(greedy(z+y+w)) == list(range(r))
    assert list(greedy(z+y+e+w+g+f)) == list(range(r))

    def parallel(prefix, u, v):
        n = len(list(greedy(prefix)))
        assert len(list(greedy(prefix+[u]))) == n+1
        assert len(list(greedy(prefix+[v]))) == n+1
        assert len(list(greedy(prefix+[u, v]))) == n+1

    for i, x in enumerate(e):
        other = [v for v in e if v != x]
        j = i//3
        parallel([y0]+other+g[:j]+g[j+1:], x, z[j])
        parallel(other+g, x, y0)
        assert x & y[j]
    for x, v in zip(f, y[1:]):
        parallel([y0], x, v)
        assert x & v
        assert sum(bool(x & u) for u in h+z+y+w) == 2
    for x, v in zip(g, z):
        parallel([], x, v)
        assert x & v


if __name__ == '__main__':
    check_cut()
    for size in (2, 3, 4, 32, 64):
        check_family(size)
    print('2000 cut instances and 5 binary family sizes passed')
