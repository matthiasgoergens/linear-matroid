"""All forward exchange graphs on five labels and all admissible gap sets."""
from itertools import combinations, product

from check_split_forest import dsu


def check(n, edges):
    xs = {x for x, y in edges}
    ys = {y for x, y in edges}
    f = {y: max(x for x in xs if (x, y) in edges) for y in ys}
    g = {x: min(y for y in ys if (x, y) in edges) for x in xs}

    def root(i):
        while g[f[i]] != i:
            assert g[f[i]] < i
            i = g[f[i]]
        return i

    roots = sorted({root(y) for y in ys})
    count = 0
    for mask in range(1 << (n-1)):
        gaps = [i for i in range(n-1) if mask >> i & 1]
        if any(not any(f[y] <= i < y for i in gaps) for y in roots):
            continue
        z = {x: next(i for i, t in enumerate(gaps) if x <= t) for x in xs}
        z.update({y: max(i for i, t in enumerate(gaps) if t < y) for y in ys})
        assert all(z[x] <= z[y] for x, y in edges)
        for mode in product(range(3), repeat=len(roots)):
            q = {}
            for y, m in zip(roots, mode):
                a, b = z[f[y]], z[y]
                k = (a ^ b).bit_length()
                i = (a >> k << k) + (1 << (k-1)) - 1 if k else a
                q[y] = gaps[(a, b, i)[m]]
            py = {y: q[root(y)] for y in ys}
            px = {x: min(py[y] for y in ys if (x, y) in edges) for x in xs}
            assert all(x <= px[x] <= py[y] < y for x, y in edges)
            count += 1
    return count


def dense(m):
    total = 0
    for k in range(m.bit_length()-2, -1, -1):
        find, join = dsu(3*m)
        for i in range(m):
            join(i+m, i+2*m)
            for j in range(i+1):
                if j >> k == i >> k:
                    join(j, i+2*m)
        total += len({find(x+m) for x in range(m)})
    assert total == 2*m-2


if __name__ == '__main__':
    n = 5
    count = 0
    for roles in product(range(2), repeat=n):
        possible = [(x, y) for x, y in combinations(range(n), 2)
                    if roles[x] and not roles[y]]
        for bits in product(range(2), repeat=len(possible)):
            count += check(n, {e for e, b in zip(possible, bits) if b})
    for h in range(10):
        dense(1 << h)
    print(count, 'gap and endpoint cases and 10 dense instances passed')
