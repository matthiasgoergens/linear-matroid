"""Dual binary coordinates. Verify parallel endpoint probes by direct spans."""
from itertools import combinations
from check_third_deadline import greedy, samples


def coords(v, basis, x):
    pivots = {}
    for j in basis:
        u, s = v[j], {j}
        while u:
            k = u.bit_length()
            if k not in pivots:
                pivots[k] = u, s
                break
            b, t = pivots[k]
            u ^= b
            s ^= t
        assert u
    u, s = v[x], set()
    while u:
        b, t = pivots[u.bit_length()]
        u ^= b
        s ^= t
    return s


def check(v, k, order, requests=None, brute=True):
    n = len(v)
    cols = set(range(k))
    rows = set(range(k, n))
    p = {x: i for i, x in enumerate(order)}
    old = p.copy()
    transformed = v.copy()
    for x in rows:
        supp = {i for i in cols if v[x] >> i & 1}
        old[x] = min(p[x], sorted([p[i] for i in supp] + [n]*3)[2])
        transformed[x] = sum(1 << i for i in supp if p[i] < old[x])
    priority = {x: (old[x], x in cols, x) for x in order}
    basis = greedy(v, sorted(order, key=priority.get, reverse=True))
    new = old.copy()
    if requests is None:
        requests = [(x, set(f)) for x in rows for size in range(3)
                    for f in combinations(range(k), size)]
    for x, force in requests:
        b = basis.copy()
        protected = set()
        for z in force:
            if z not in b:
                evict = min(coords(v, b, z) - protected, key=priority.get)
                b.remove(evict)
                b.add(z)
            protected.add(z)
        supp = coords(v, b, x)
        t = min([p[x]] + [old[i] for i in supp - force])
        if brute:
            for threshold in range(old[x]+1, p[x]+1):
                pool = force | {i for i in order if old[i] >= threshold}
                before = greedy(v, pool)
                assert (len(greedy(v, pool | {x})) == len(before)) == (t >= threshold)
        if t > new[x]:
            new[x] = t
            transformed[x] = sum(1 << i for i in supp & force)
    seq = sorted(order, key=lambda i: (new[i], priority[i]), reverse=True)
    assert greedy(v, seq) == greedy(transformed, seq)

    def reports(d):
        return cols - greedy(v, sorted(order, key=lambda i: (d[i], i in rows), reverse=True))
    a, b = reports(old), reports(new)
    assert a <= b <= reports(p)
    return len(a), len(b)


def family(s):
    edges = list(combinations(range(s), 2))
    m = 2*s
    k = m + len(edges)
    v = [1 << i for i in range(k)] + [1 << i for i in range(m)]
    v.extend((1 << (m+j)) | (3 << (2*a)) | (3 << (2*b))
             for j, (a, b) in enumerate(edges))
    assert check(v, k, list(range(2*k)),
                 [(k+i, {i}) for i in range(m, k)], False) == (m, k)


if __name__ == '__main__':
    from itertools import islice
    counts = [check(*args) for args in islice(samples(), 1000)]
    print('1000 random instances,', sum(b-a for a,b in counts), 'additional reports')
    for size in range(3, 13):
        family(size)
    print('separation family passed')
