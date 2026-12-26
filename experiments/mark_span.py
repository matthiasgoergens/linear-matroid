"""Check the positive binary and negative rational families in MARK_SPAN.md."""
from rank_split import rank


def positive(m):
    # Columns given as bitsets. The last ordinary index denotes the star.
    y = [f'y{i}' for i in range(m+2)]
    x = [f'x{i}' for i in range(m+2)]
    h, g = ['h','j'], ['g','k']
    v = {a: 1 << i for i,a in enumerate(y+h)}
    for i in range(m+2):
        v[x[i]] = v[y[i]] ^ v[h[int(i == m+1)]]
    v[g[0]], v[g[1]] = v[x[0]], v[x[-1]]

    def r(seq):
        return rank(v[i] for i in seq)

    def greedy(seq, fixed=()):
        out = list(fixed)
        for a in seq:
            if r(out+[a]) > len(out):
                out.append(a)
        return set(out[len(fixed):])

    p = x+y
    q = [y[0],x[0]]+y[1:]+[x[-1]]+x[1:-1]
    t = [y[0]]+x[:-1]+y[1:]+[x[-1]]
    assert greedy(h+p+g) == set(h+x)
    assert greedy(g+q+h) == set(g+y)
    assert greedy(q,h) == greedy(q,g) == set(y)
    marks = greedy(q)-set(y)
    assert marks == {x[0],x[-1]}
    assert all(any(q.index(b) < q.index(a) <= q.index(c) for a in marks)
               for b,c in zip(y,x))
    assert all(r(y+[a]) == len(y)+1 for a in x)
    for i,a in enumerate(t):
        for b in t[:i]:
            assert p.index(b) < p.index(a) or q.index(b) < q.index(a)
        if a in y:
            prefix = y+q[:q.index(a)]
            assert r(prefix+t[:i]) == r(prefix)
    assert greedy(t,h) & set(x) == set(x[1:-1])
    return m


def negative(n):
    def r(cols):
        basis = {}
        for c in cols:
            for i, b in basis.items():
                if c[i]:
                    c = [u*b[i]-v*c[i] for u,v in zip(c,b)]
            if any(c):
                basis[next(i for i,u in enumerate(c) if u)] = c
        return len(basis)

    y = [[int(i == j) for j in range(n+1)] for i in range(n)]
    h = [0]*n+[1]
    g = [-1]*n+[1]
    x = [col[:-1]+[1] for col in y]
    for a in (x,y):
        assert r(a+[g]) == r(a+[h]) == n+1
    for a,b in ((x,y),(y,x)):
        for i,c in enumerate(b):
            assert r(a+[c]) == n+1
            for j in range(n):
                other = a[:j]+a[j+1:]+[c]
                assert r(other+[g]) == n+1
                assert (r(other+[h]) == n+1) == (i == j)
    return n


if __name__ == '__main__':
    print('binary retained:', [positive(m) for m in (1,2,4,8,16,32,64)])
    print('rational obstruction ranks:', [negative(n) for n in (2,3,4,8,16)])
