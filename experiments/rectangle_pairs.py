"""Check the recursive binary construction with two reversed matchings."""
from interval_factor import indices, inverse


def factor(rows):
    """GF(2) rank factorisation into coordinates and independent bit rows."""
    pivots, coords, basis = {}, [], []
    for x in rows:
        c = 0
        while x:
            j = pivots.setdefault(x.bit_length(), len(basis))
            if j == len(basis):
                basis.append(x)
            c ^= 1 << j
            x ^= basis[j]
        coords.append(c)
    return coords, basis


def core(f, d):
    return [(1 << i) ^ a ^ b for i, (a, b) in enumerate(zip(f, d))]


def design(h):
    # Even labels x, odd labels y. Blocks L,U,R,T in index order.
    if h == 0:
        return [0], [0], [0, 1], [1, 0]
    f, d, p, q = design(h-1)
    e, v = factor(core(f, d))
    n, r = len(f), len(v)
    right, t = n+r, 2*n+r
    F = [a | (x << n) for a, x in zip(f, e)] + [
        a << right for a in v+f] + [0]*r
    D = d + [0]*r + [(b << right) | (x << t) for b, x in zip(d, e)] + v
    ux = [2*(n+i) for i in range(r)]
    tx = [2*(t+i) for i in range(r)]
    uy, ty = [x+1 for x in ux], [x+1 for x in tx]
    P = ux + [z+2*right for z in p] + tx + ty + p + uy
    Q = ty + q + uy + ux + [z+2*right for z in q] + tx
    return F, D, P, Q


def double(rows):
    return [sum(3 << (2*j) for j in indices(row)) for row in rows for _ in range(2)]


def positions(order, r, side):
    m = len(order)
    first = [2*i+side for i in range(m, m+r)]
    middle = [2*z-z%2+k for z in order for k in (0, 2)]
    labels = first + middle + [x ^ 1 for x in first]
    assert sorted(labels) == list(range(2*(m+r)))
    return {z: i for i, z in enumerate(labels)}


def check_matching(f, d, p, q, r):
    n = len(f)
    assert len(factor(core(f, d))[1]) == r
    m = 2*n
    A = [a ^ (1 << i) for i, a in enumerate(double(f))]
    B = [b ^ (1 << (i ^ 1)) for i, b in enumerate(double(d))]
    delta = [a ^ b for a, b in zip(inverse(A), B)]
    assert delta == double(core(f, d))
    G, H = factor(delta)
    assert len(H) == r
    matrix = [b | (g << m) for b, g in zip(B, G)] + [
        row | (1 << (m+i)) for i, row in enumerate(H)]
    inv = inverse(matrix)
    assert [x & ((1 << m)-1) for x in inv[:m]] == A
    P, Q = positions(p, r, 0), positions(q, r, 1)
    for rows, side, good, other in [(inv, 0, P, Q), (matrix, 1, Q, P)]:
        reversed_edges = set()
        for i, row in enumerate(rows):
            for j in indices(row):
                a, b = 2*i+side, 2*j+1-side
                assert good[a] < good[b]
                if max(i, j) < m and other[b] < other[a]:
                    reversed_edges.add((i, j))
        assert reversed_edges == {(i, i ^ side) for i in range(m)}
    return n, r, m+r, 2*r, m, m


def check(h):
    f, d, p, q = design(h)
    r = 3**h
    assert len(f) == 2*r-2**h
    print(h, *check_matching(f, d, p, q, r))


if __name__ == '__main__':
    print('h n rank_delta basis_size extras diagonal swaps')
    for height in range(6):
        check(height)
