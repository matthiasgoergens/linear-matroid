"""Two true optima with long forced paths. Run from the repository root."""
from interval_factor import indices, inverse


def product(row, cols):
    return sum(1 << i for i, col in enumerate(cols) if (row & col).bit_count() % 2)


def design(h, q):
    # Even labels are x, odd labels y. C has y rows, x columns.
    if not h:
        return [1], [1], [1], [0, 1], [1, 0], {}
    c, e, f, p, order, paths = design(h-1, q)
    n, a = len(c), 1 << (h-1)
    axes = [1 << i for i in range(a)]
    u, t = 2*n, 2*n+q*a
    C = [row | (product(x, f) << n) | (x << u) for row, x in zip(c, e)]
    C.extend(row << n for row in c)
    for j in range(q):
        for x in axes:
            tail = x << (u+(j+1)*a) if j+1 < q else product(x, f) << n
            C.append((x << (u+j*a)) | tail)
    C.extend(x << t for x in axes)
    E = e + [x << a for x in e] + [0]*((q-1)*a) + [x << a for x in axes] + [
        x | (x << a) for x in axes]
    F = f + [x | (x << a) for x in f] + axes + [0]*((q-1)*a) + [x << a for x in axes]
    ux = [2*i for i in range(u, t)]
    uy = [i+1 for i in ux]
    tx = [2*i for i in range(t, t+a)]
    ty = [i+1 for i in tx]
    P = ux + [i+2*n for i in p] + tx + ty + p + uy
    Q = ty + order + [v for x in ux for v in (x+1, x)] + [i+2*n for i in order] + tx
    new = {**paths, **{i+n: [v+2*n for v in path] for i, path in paths.items()}}
    for i in range(a):
        new[t+i] = [ty[i]] + [v for j in range(q) for v in
                              (2*(u+j*a+i), 2*(u+j*a+i)+1)] + [tx[i]]
    return C, E, F, P, Q, new


def check(h, q):
    c, e, f, p, order, paths = design(h, q)
    n, t = len(c), 1 << h
    assert 2*len(paths) == h*t and n == t+(q+1)*len(paths)
    assert sorted(p) == sorted(order) == list(range(2*n))
    P = {x: i for i, x in enumerate(p)}
    Q = {x: i for i, x in enumerate(order)}
    d = [row ^ product(x, f) for row, x in zip(c, e)]
    # Construct the whole representation, including the exceptional labels.
    matrix = [row | (x << n) for row, x in zip(d, e)] + [
        product(1 << j, f) | (1 << (n+j)) for j in range(t)]
    inv = inverse(matrix)
    assert inverse(inv) == matrix
    for i in range(n, n+t):
        P[2*i], P[2*i+1] = -i, 2*n+i
        Q[2*i+1], Q[2*i] = -i, 2*n+i
    g, b = set(), set()
    for i, row in enumerate(inv):
        for j in indices(row):
            x, y = 2*i, 2*j+1
            assert P[x] < P[y]
            if max(i, j) < n and Q[y] < Q[x]:
                g.add((x, y))
    for j, row in enumerate(matrix):
        for i in indices(row):
            x, y = 2*i, 2*j+1
            assert Q[y] < Q[x]
            if max(i, j) < n and P[x] < P[y]:
                b.add((x, y))
    assert g == {(2*i, 2*i+1) for i in range(n)}
    expected = set()
    used = set()
    for i, path in paths.items():
        assert len(path) == 2*q+2 and path[0] == 2*i+1 and path[-1] == 2*i
        for v in path:
            assert v not in used
            used.add(v)
        for v, w in zip(path, path[1:]):
            expected.add((v,w) if v%2 == 0 else (w,v))
    assert b == expected and len(used) == 2*(n-t)
    return len(paths)


if __name__ == '__main__':
    print(sum(check(h, q) for q in (1, 2, 3, 7, 12) for h in range(7)),
          'forced paths checked')
