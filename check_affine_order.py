"""Evaluate binary columns, invert affine comparisons and check posteriors."""
from itertools import product
from math import comb
from random import Random
from check_boundary import greedy


def transform(m, cols, b):
    a = [b]
    for col in cols:
        a += [v ^ col for v in a]
    assert len(a) == len(set(a)) == 1 << m
    return a


def sample(m, rng):
    cols = []
    while len(cols) < m:
        col = rng.randrange(1 << m)
        if col not in transform(len(cols), cols, 0):
            cols.append(col)
    return transform(m, cols, rng.randrange(1 << m))


def recover(m, compare):
    # Each truth table below contains bits inferred from m comparisons.
    n = 1 << m
    rows = []
    for _ in range(m):
        v = next(x for x in range(1,n) if all(r[0] == r[x] for r in rows))
        r = [int(not compare(0, v))]
        for j in range(m):
            bit = r[0] ^ int(not compare(1 << j, (1 << j)^v))
            r += [b ^ bit for b in r]
        rows.append(r)
    return {x for x in range(n) if 2*sum(r[x] for r in rows) < m}


def test(m, a):
    points = range(1 << m)
    mons = [x for x in points if 2*x.bit_count() < m]
    cols = [sum(1 << i for i,t in enumerate(mons) if x&t == t) for x in points]
    g = greedy(cols, (), sorted(points, key=a.__getitem__))
    assert g == {x for x in points if a[x] in mons}
    assert recover(m, lambda x,y: a[x] < a[y]) == g
    return g


def exhaustive():
    m = 3
    states = []
    for cols in product(range(8), repeat=3):
        if len(greedy(list(cols), (), range(3))) < 3:
            continue
        for b in range(8):
            a = transform(m, cols, b)
            states.append((a, test(m, a)))
    assert len(states) == 1344
    for q in range(1, m+1):
        groups = {}
        for a,g in states:
            key = tuple(a[x] < a[x^1] for x in [0,2,4][:q])
            groups.setdefault(key, []).append(g)
        for group in groups.values():
            for x in range(8):
                bias = abs(2*sum(x in g for g in group) - len(group))
                assert bias * 2**(m-1) == (len(group)*comb(m-1,m//2) if x < 2**q else 0)


if __name__ == '__main__':
    exhaustive()
    rng = Random(812)
    for m in [1,3,5,7,9]:
        points = range(1 << m)
        ball = {x for x in points if x.bit_count() <= m//2}
        overlaps = [len(ball & {x^v for x in ball}) for v in points]
        assert all((overlaps[v] == overlaps[1]) == (v.bit_count() <= 2)
                   for v in range(1,1 << m))
        for _ in range(50):
            test(m, sample(m, rng))
    print('1344 affine orders at m=3, 250 sampled orders, ball overlaps through m=9')
