"""Check the two local certificates and the rank toll in CONFLICT_SCAN.md."""


def verify(X, Y, I, J, row, col, p, q, r, greedy, S):
    U = X | Y
    before = lambda T: {z:(z not in T, p[z]) for z in U}
    D = {x for x in X if not any(row[x] == row[y] and col[x] == col[y]
                                  and p[x] < p[y] and q[y] < q[x] for y in S)}
    K = Y-S
    w = r(U)-len(Y)
    V = D & greedy(U, before(K), J, r)
    assert len(D)+len(S) <= len(X)+w+len(V)
    W = X & greedy(U-S, q, I, r)
    L, F = {}, {}
    for x in V:
        keep = {y for y in S if row[y] == row[x]}
        basis = greedy((U-S) | keep, q, I, r)
        assert x not in basis
        L[x] = {z for z in basis if r(I | (basis-{z}) | {x}) == len(I)+len(Y)}
        assert all(q[z] < q[x] for z in L[x])
        assert all(z in W and row[x] != row[z] for z in L[x] & X)
        drop = {y for y in S if col[y] == col[x]}
        basis = greedy(U, before(Y-drop), J, r)
        assert x in basis
        F[x] = {z for z in U-basis if r(J | (basis-{x}) | {z}) == len(J)+len(Y)}
        assert all(p[x] < p[z] for z in F[x])
        assert F[x] & Y <= drop and L[x] & S <= keep
        assert not L[x] & F[x] & Y
        assert r(I | L[x] | {x}) == r(I | L[x])
        assert r(J | (U-F[x])) > r(J | (U-F[x]-{x}))
    # Any test order. Pay only for requirements forbidden later or now.
    for pos in (p,q):
        order = sorted(V,key=pos.get)
        paid, forbidden = set(), set()
        for x in reversed(order):
            if x in forbidden:
                break
            forbidden.update(F[x] | {x})
            paid.update(L[x] & forbidden)
        else:
            assert len(V) <= w+r(I | K | paid)-r(I | K)
    # Check all column masks for the activation test when small.
    C = {z for x in V for z in L[x] & X if p[x] < p[z]}
    danger = {x: {col[y] for y in V if p[x] <= p[y] and
                  (L[x]-C) & (F[y] | {y})} for x in V}
    assert all(col[x] not in danger[x] for x in V)
    cols = sorted({col[x] for x in V})
    for bits in range(1 << min(len(cols), 8)):
        active = {c for i,c in enumerate(cols) if bits & (1 << i)}
        chosen = {x for x in V if col[x] in active and not danger[x] & active}
        assert len(chosen) <= w + r(I | K | C)-r(I | K)
    return len(V), sum(bool(L[x] & F[x]) for x in V)
