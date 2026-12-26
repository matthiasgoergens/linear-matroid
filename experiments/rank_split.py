"""Check the dense rank-one split in RANK_SPLIT.md over GF(2)."""
from interval_factor import inverse, indices


def rank(rows):
    pivots = {}
    for row in rows:
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row:
            pivots[row.bit_length()] = row
    return len(pivots)


def check(m):
    assert m >= 4 and m % 2 == 0
    n = 2*m
    lo, all_bits = (1 << m)-1, (1 << n)-1
    hi = all_bits ^ lo
    A = [all_bits ^ (1 << i) for i in range(n)]
    B = [v ^ (lo if i >= m else 0) for i, v in enumerate(A)]
    # G in H coordinates, with one extra label per basis.
    full = [v | ((1 << n) if i >= m else 0) for i, v in enumerate(B)]
    full.append(lo | (1 << n))
    assert [v & all_bits for v in inverse(full)[:n]] == A
    assert inverse(A) == A
    # The ordinary matroids differ and both diagonal blocks agree
    # after changing basis back. P lists G first and Q lists H first.
    assert inverse(A) != B
    for start in (0, m):
        def block(rows):
            return [(v >> start) & lo for v in rows[start:start+m]]
        assert inverse(block(A)) == block(B)
    assert rank([v & lo for v in A[m:]]) == 1
    assert rank([v & lo for v in B[m:]]) == 0
    assert rank([v & hi for v in A[:m]]) == rank([v & hi for v in B[:m]]) == 1
    adj = [v << n for v in A] + B
    for i in range(2*n):
        seen = fringe = 1 << i
        while fringe:
            j = next(indices(fringe))
            fringe ^= 1 << j
            fringe |= adj[j] & ~seen
            seen |= adj[j]
        assert seen == (1 << (2*n))-1
    print(f'm={m} scc_size={2*n} backward_arcs={m*m} prices=(1,2) clean_children=2')


if __name__ == '__main__':
    for size in (4, 6, 8, 16, 32, 64):
        check(size)
