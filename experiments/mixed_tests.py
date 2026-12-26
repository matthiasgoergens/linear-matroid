"""Check the binary family of MIXED_TESTS.md using bit matrices."""
from interval_factor import inverse, indices


def pattern(h, start=0):
    if not h:
        return [[start]], [('y', start), ('b', start)], set(), set()
    left, lq, lc, ld = pattern(h-1, start)
    l = set(sum(left, []))
    right, rq, rc, rd = pattern(h-1, start+len(l))
    r = set(sum(right, []))
    mid = list(range(max(r)+1, max(r)+1+2**(h-1)))
    return (right+[mid]+left,
            [('y', i) for i in reversed(mid)] + lq + rq + [('b', i) for i in mid],
            lc | rc | {(i, j) for i in l for j in r},
            ld | rd | {(i, j) for i in r for j in mid} | {(i, j) for i in mid for j in l})


def check(h):
    groups, events, ca, da = pattern(h)
    n = sum(map(len, groups))
    assert 2*n == (h+2)*2**h and len(groups) == 2**(h+1)-1
    gaps = [(i, j) for group in groups for i, j in zip(group, group[1:])]
    b, y, a, d, u, t, l, r = [[(ch, i) for i in range(n)] for ch in 'byadutlr']
    c, z, v, w = [[(ch, i) for i, j in gaps] for ch in 'czvw']
    g, f = b+a+l+u+c+v, y+r+d+t+z+w
    s = len(g)
    after = {b[i]: z[k] for k, (i,j) in enumerate(gaps)}
    after.update({y[j]: v[k] for k, (i,j) in enumerate(gaps)})

    def expand(items, second):
        for x in items:
            if second and x[0] == 'y':
                yield t[x[1]]
                yield u[x[1]]
            yield x
            if x in after:
                yield after[x]

    pe = [x for group in groups for x in ([b[i] for i in group] + [d[i] for i in group]
              + [a[i] for i in group] + [y[i] for i in reversed(group)])]
    p = c+u+l+list(expand(pe, False))+w+t+r
    q = w+d+r+l+list(expand(events, True))+a+c
    C = [1 << i for i in range(n)]
    for i, j in ca:
        C[i] |= 1 << j
    X = [row ^ (1 << i) for i, row in enumerate(inverse(C))]
    pairs = set(zip(g, f))
    swapped = set(zip(f, a+l+b+u+c+v))
    ga = pairs | set(zip(u, y)) | {(b[i], t[j]) for i, row in enumerate(X) for j in indices(row)}
    ha = swapped | set(zip(d, a)) | {(y[i], b[j]) for i,j in da}
    for k, (i,j) in enumerate(gaps):
        ga.update([(b[i], z[k]), (v[k], y[i])])
        ha.update([(z[k], b[j]), (y[j], v[k])])

    def backwards(order, edges):
        pos = {x: i for i, x in enumerate(order)}
        assert len(pos) == len(order) == 2*s
        return {(x, r) for x, r in edges if pos[x] > pos[r]}

    assert not backwards(p, ga) and not backwards(q, ha)
    assert backwards(q, ga) == pairs and backwards(p, ha) == swapped
    common = (ga-pairs) | (ha-swapped)
    assert not backwards(p, common) and not backwards(q, common)

    def matrix(rows, cols, edges):
        rid, cid = [{x: i for i,x in enumerate(seq)} for seq in (rows, cols)]
        bits = [0]*s
        for x, r in edges:
            bits[rid[x]] |= 1 << cid[r]
        return bits

    A, B = matrix(g, f, ga), matrix(f, g, ha)
    opp = inverse(B)
    assert all(opp[i] & (1 << i) for i in range(n))
    assert not backwards(p, {(g[i], f[j]) for i,r in enumerate(opp) for j in indices(r)})
    inv = inverse(A)
    assert [r & ((1 << n)-1) for r in inv[:n]] == C
    assert {(i, j) for i in range(n) for j in indices(B[i]) if j < n} == da
    # Pivot every u,t pair at once. In B the two labels are parallel.
    # In A replace the t columns of A by the corresponding unit vectors.
    mask = ((1 << n)-1) << (3*n)
    mixed = inverse([(row & ~mask) | ((1 << i) & mask) for i, row in enumerate(A)])
    assert [row & ((1 << n)-1) for row in mixed[:n]] == [1 << i for i in range(n)]
    assert all(B[i] == 1 << i for i in range(3*n, 4*n))
    for j in range(1, 3):
        mask = ((1 << n)-1) << (j*n)
        assert all((mixed[i] & mask) == 1 << i and not (B[i] & mask)
                   for i in range(j*n, (j+1)*n))
    full = [r | (1 << (s+i)) for i, r in enumerate(B)]
    full += [(r ^ B[i]) | (1 << (s+i)) for i, r in enumerate(inv)]
    assert [r & ((1 << s)-1) for r in inverse(full)[:s]] == A
    print(f'h={h} main={n} rank={2*s} triangular_cap={2**h} order_cap={len(groups)}')


if __name__ == '__main__':
    for height in range(7):
        check(height)
