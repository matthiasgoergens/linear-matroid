"""Binary grid, fixed-order mask caps and a shared-seed scan."""
from itertools import product
from interval_factor import inverse, indices


def check(n):
    coords = list(product(range(n), range(n), range(2)))
    s = len(coords)
    X, Y = range(s), range(s, 2*s)
    A, B = [0]*s, [0]*s
    for i, (r, c, a) in enumerate(coords):
        for j, (t, u, b) in enumerate(coords):
            if i == j or (r == t and c < u):
                A[i] |= 1 << j
            if i == (j ^ 1) or (c == u and r < t):
                B[i] |= 1 << j
    # H coordinate basis, G columns, ordinary labels followed by extras.
    mat = [v | (1 << (s+i)) for i, v in enumerate(B)]
    mat += [(v ^ B[i]) | (1 << (s+i)) for i, v in enumerate(inverse(A))]
    assert [v & ((1 << s)-1) for v in inverse(mat)[:s]] == A

    def key(x, swap):
        r, c, a = coords[x % s]
        if swap:
            r, c = c, r
        return r, (x >= s) ^ swap, -c, a

    p, q = [{x: key(x, swap) for x in range(2*s)} for swap in (False, True)]
    for i, j in ((i, j) for i, row in enumerate(A) for j in indices(row)):
        assert p[i] < p[s+j] and (q[i] > q[s+j]) == (i == j)
    for i, j in ((i, j) for i, row in enumerate(B) for j in indices(row)):
        assert q[s+i] < q[j] and (p[s+i] > p[j]) == (i == (j ^ 1))

    # In every direction only one line can use each label. Test every
    # mask of a representative line, even without colour restrictions.
    for graph, source, target, rank, axis in [(A, X, Y, p, 0), (B, Y, X, q, 1)]:
        arcs = [(source[i], target[j]) for i, v in enumerate(graph) for j in indices(v)
                if coords[i][axis] == 0]
        for dual in (False, True):
            support = {}
            for x, y in arcs:
                if dual:
                    x, y = y, x
                support.setdefault(y, []).append(x)
            pick = min if dual else max
            labels = sorted(set(sum(support.values(), [])))
            assert len(labels) == 2*n
            for mask in range(1 << len(labels)):
                keep = {labels[i] for i in indices(mask)}
                last = {pick(xs, key=rank.get) for row in support.values() if (xs := keep.intersection(row))}
                assert len(last) <= 2

    # Compute actual greedy answers from both ordinary binary matrices.
    def scan(basis, others, rows, order):
        vec = {x: 1 << i for i, x in enumerate(basis)}
        vec.update({y: sum(1 << i for i,v in enumerate(rows) if (v >> j) & 1)
                    for j, y in enumerate(others)})
        piv = {}
        out = set()
        for x in order:
            v = vec[x]
            while v and v.bit_length() in piv:
                v ^= piv[v.bit_length()]
            if v:
                piv[v.bit_length()] = v
                out.add(x)
        return out

    order = [x for i in range(0, s, 2) for x in (s+i, i, i+1, s+i+1)]
    shared = scan(X, Y, A, order) & scan(Y, X, B, order)
    assert shared == set(Y[::2])
    print(f'n={n} pairs={s} each_mask_cap={2*n} common={len(shared)}')


if __name__ == '__main__':
    for size in range(1, 8):
        check(size)
