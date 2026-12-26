"""Both order-cover tests fail, but two common-basis tests suffice."""
from interval_factor import inverse, indices


def check(n):
    b, y, a, d = [[(l, i) for i in range(n)] for l in 'byad']
    c, z, v, w = [[(l, i) for i in range(n-1)] for l in 'czvw']
    g, h = b+a+c+v, y+d+z+w
    s = len(g)
    left = [b[0]]
    right = [y[-1]]
    for i in range(n-1):
        left.extend([z[i], b[i+1]])
        right.extend([v[n-2-i], y[n-2-i]])
    p, q = c+a+left+right+d+w, w+d+right+left+a+c
    pairs = set(zip(g, h))
    swap = set(zip(h, a+b+c+v))
    ga = pairs | set(zip(b, z)) | set(zip(v, y))
    ha = swap | set(zip(z, b[1:])) | set(zip(y[1:], v))

    def matrix(rows, cols, edges):
        return [sum(1 << j for j, t in enumerate(cols) if (x, t) in edges)
                for x in rows]

    def arcs(mat, rows, cols):
        return {(rows[i], cols[j]) for i, r in enumerate(mat) for j in indices(r)}

    def backwards(order, edges):
        pos = {x: i for i, x in enumerate(order)}
        assert len(order) == len(pos) == 2*s
        return {(x, t) for x, t in edges if pos[x] > pos[t]}

    A, B = matrix(g, h, ga), matrix(h, g, ha)
    C = inverse(A)
    full = [r | (1 << (s+i)) for i, r in enumerate(B)]
    full += [(r ^ B[i]) | (1 << (s+i)) for i, r in enumerate(C)]
    assert [r & ((1 << s)-1) for r in inverse(full)[:s]] == A
    assert not backwards(p, ga) and not backwards(q, ha)
    assert not backwards(q, arcs(C, h, g))
    assert not backwards(p, arcs(inverse(B), g, h))
    assert backwards(q, ga) == pairs and backwards(p, ha) == swap
    common = (ga - pairs) | (ha - swap)
    for chain in [left, right]:
        assert set(zip(chain, chain[1:])) <= common
    for rows, cols in [(y, b), (d, a)]:
        block = {(x, t) for x in rows for t in cols}
        assert arcs(C, h, g) & block == set(zip(rows, cols))
        assert not ha & block
    print(f'n={n} rank={2*s} adjacent_lower_bound={n} triangular_tests=2')


if __name__ == '__main__':
    for size in (2, 3, 4, 8, 16, 32, 64):
        check(size)
