"""Possible exchanges between two chains, conditioned on a third chain."""
from itertools import product


def grid(a, b):
    # Coordinates on the two flags. Hub i has b private rows immediately
    # above it in the order, and likewise for the columns.
    n = a*b+a+b
    rows = [(b+1)*i-1 for i in range(1, a+1)]
    cols = [(a+1)*j-1 for j in range(1, b+1)]
    x = [1 << i for i in range(n)]
    y = [1 << (i+n) for i in range(n)]
    for i, r in enumerate(rows):
        y[n-a+i] = x[r]
    for j, c in enumerate(cols):
        x[n-b+j] = y[c]
    u, v = x.copy(), y.copy()
    middle = []
    for i, r in reversed(list(enumerate(rows))):
        for j, c in reversed(list(enumerate(cols))):
            # Merge two shared coordinates. In the quotient u[r] = v[c].
            middle.append(u[r] ^ v[c])
            # Split using the next two unused coordinates.
            s, t = r-b+j, c-a+i
            middle.append(u[r] ^ u[s] ^ v[t])
            # Replace the representative at each hub by adding an earlier
            # coordinate of the same flag. This preserves every prefix span.
            u[r] ^= u[s]
            v[c] ^= v[t]
    return x, middle, y, set(rows), set(cols)


def insert(base, x):
    while x:
        j = x.bit_length()
        if j not in base:
            base[j] = x
            return True
        x ^= base[j]
    return False


def scan(chains, order):
    base = {}
    return {(i,j) for i in order for j,x in enumerate(chains[i]) if insert(base, x)}


def check(chains, rows, cols):
    x, middle, y = chains
    n = len(x)
    p = scan(chains, [0,1,2])
    q = scan(chains, [2,1,0])
    assert p-q == {(0,i) for i in range(n)}
    assert q-p == {(2,i) for i in range(n)}
    edges = set()
    base = {}
    for k in range(len(middle)+1):
        # For each x, find the first y whose addition destroys its marginal.
        left = base.copy()
        for i, u in enumerate(x):
            both = left.copy()
            if insert(left, u):
                for j,v in enumerate(y):
                    insert(both, v)
                    if not insert(both.copy(), u):
                        edges.add((i,j))
                        break
        if k < len(middle):
            insert(base, middle[k])
    assert all(i in rows or j in cols for i,j in edges)
    assert {(i,j) for i in rows for j in cols} <= edges
    # A matching saturating all hubs with non-hub partners.
    assert all((r,n-len(rows)+i) in edges for i,r in enumerate(sorted(rows)))
    assert all((n-len(cols)+j,c) in edges for j,c in enumerate(sorted(cols)))
    return edges


if __name__ == '__main__':
    # Tree-path coordinates in the bit order 4,1,2,8.
    assert check(([1,2,5],[4,8],[10,7,3]), {1}, {1}) == {
        (0,1),(1,0),(1,1),(1,2),(2,1)}
    for a,b in product(range(1,7), repeat=2):
        x,m,y,r,c = grid(a,b)
        check((x,m,y),r,c)
    print('Graphic witness and 36 binary grids passed')
