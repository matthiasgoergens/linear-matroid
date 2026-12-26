"""Binary representation and order checks for ADJACENT_BUDGET.md."""
from interval_factor import inverse, indices


def check(n):
    # Uppercase names belong to G, lowercase to H. B/b are the main pairs.
    b, y = [[(a, i) for i in range(n)] for a in 'Bb']
    c, z, v, w = [[(a, i) for i in range(n-1)] for a in 'CcVv']
    g, h = b+c+v, y+z+w
    s = len(g)
    p, q = list(v), list(z)
    for i in range(n):
        p.extend([b[i], y[i]])
        if i+1 < n:
            p.extend([c[i], z[i]])
    for i in reversed(range(n)):
        q.extend([y[i], b[i]])
        if i:
            q.extend([w[i-1], v[i-1]])
    p.extend(w)
    q.extend(c)
    assert len(set(p)) == len(set(q)) == 2*s
    a = [1 << i for i in range(s)]
    d = [0]*s
    for i in range(n-1):
        a[g.index(b[i+1])] |= 1 << h.index(w[i])
        a[g.index(v[i])] |= 1 << h.index(y[i])
        d[h.index(y[i])] |= 1 << g.index(c[i])
        d[h.index(z[i])] |= 1 << g.index(b[i+1])
        d[h.index(w[i])] |= 1 << g.index(v[i])
    # H coordinates of G. Complete with s extra labels on each side.
    mat = [r | (1 << (s+i)) for i, r in enumerate(d)]
    mat += [(r ^ d[i]) | (1 << (s+i)) for i, r in enumerate(inverse(a))]
    inv = inverse(mat)
    assert inverse(inv) == mat
    assert [r & ((1 << s)-1) for r in inv[:s]] == a

    def arcs(rows, left, right):
        return {(left[i], right[j]) for i, r in enumerate(rows) for j in indices(r)}

    ga, ha = arcs(a, g, h), arcs(d, h, g)
    pairs, helpers = set(zip(g, h)), set(zip(w, v))

    def forward(order, edges):
        pos = {x: i for i, x in enumerate(order)}
        return {(a, b) for a, b in edges if pos[a] < pos[b]}

    assert forward(p, ga) == ga and forward(q, ha) == ha
    assert ga - forward(q, ga) == pairs
    assert ha - forward(p, ha) == helpers
    common = (ga - pairs) | (ha - helpers)
    for i in range(n-1):
        for chain, arcs_ in [(p[4*i+n-1:4*i+n+4], ga | (ha-helpers)),
                             ([y[i+1], b[i+1], w[i], v[i], y[i]],
                              ha | (ga-pairs) | {(l, u) for u, l in pairs})]:
            assert set(zip(chain, chain[1:])) <= arcs_
    assert forward(p, common) == common
    assert all(p.index(x)+1 == p.index(t) for x, t in zip(b+c, y+z))
    print(f"n={n} rank={2*s} common_order_lower_bound={n} adjacent_orders=1")


if __name__ == '__main__':
    for size in (2, 3, 4, 8, 16, 32, 64):
        check(size)
