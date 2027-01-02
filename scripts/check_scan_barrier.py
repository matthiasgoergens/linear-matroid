"""Binary checks of both answer cells, the matching and the sharp nested run."""
from functools import reduce
from operator import xor


def check(k, m):
    groups = range(k)
    slots = [(i, j) for i in groups for j in range(m)]
    a, b, t, e, h = [{s: (ch, *s) for s in slots} for ch in 'abteh']
    c, d = [{i: (ch, i) for i in groups} for ch in 'cd']

    def labels(*parts):
        return [x for part in parts for x in part.values()]

    G = labels(a, b, t, c)
    H = labels(e, d, h, b)
    p = labels(e, d, h, c, b, a, t)
    v = {x: 1 << i for i, x in enumerate(G)}
    for s in slots:
        v[e[s]] = v[a[s]] ^ v[b[s]]
        v[h[s]] = v[a[s]] ^ v[t[s]]
    for i in groups:
        v[d[i]] = v[c[i]] ^ reduce(xor, (v[x] for x in e.values()))

    def rank(items):
        pivots = {}
        for x in items:
            z = v[x]
            while z and z.bit_length() in pivots:
                z ^= pivots[z.bit_length()]
            if z:
                pivots[z.bit_length()] = z
        return len(pivots)

    def closure(rel):
        rel = set(rel)
        for x in p:
            rel |= {(u, w) for u, y in rel if y == x for z, w in rel if z == x}
        assert all(u != w for u, w in rel)
        return rel

    def cell(basis):
        assert rank(basis) == len(G)
        return closure(P | {(y, x) for x in set(p) - set(basis) for y in basis
                            if rank((set(basis) - {y}) | {x}) == len(G)})

    P = closure([(a[s], t[s]) for s in slots] +
                [(c[s[0]], b[s]) for s in slots] +
                [(h[s], c[i]) for s in slots for i in groups if s[0] != i])
    A, B = cell(G), cell(H)
    assert {(x, y) for x, y in A if p.index(x) < p.index(y)} == P
    assert all(p.index(x) < p.index(y) for x, y in B)
    for s in slots:
        assert (a[s], b[s]) not in A
        assert (e[s], b[s]) in B and (b[s], a[s]) in B
        assert rank(set(p) - {a[s], b[s], t[s]}) == len(G) - 1

    def witness(K, y, x):
        assert (y, x) in A and p.index(x) < p.index(y)
        assert not K & {x, y} and all(u in K for u, z in P if z in K | {x, y})
        assert rank(K) + 1 == rank(K | {x}) == rank(K | {y}) == rank(K | {x, y})

    def scan(K, y, x):
        J = set(K)
        for z in p:
            if rank(J | {z, y}) == rank(J | {z}):
                assert z == x
                witness(J, y, x)
                K.add(y)
                return
            J.add(z)
        raise AssertionError

    K = set()
    for i in groups:
        K.update(h[s] for s in slots if s[0] != i)
        scan(K, c[i], d[i])
        for s in slots:
            if s[0] == i:
                K.add(b[s])
                scan(K, a[s], e[s])
                witness({a[s]}, t[s], h[s])
                if i == 0:
                    scan(K, t[s], h[s])
    print(k, m, 'groups and slots checked,', len(p), 'labels')


for dimensions in [(2, 1), (3, 2), (4, 3)]:
    check(*dimensions)
