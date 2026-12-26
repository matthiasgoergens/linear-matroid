"""Three independent calculations of the paired size across a cut."""
from random import Random
from check_free_merge import binary, masks
from check_batch_repair import vamos


def slices(r, a):
    n = len(r)
    b = n-1-a
    score = [0]*n
    for s in range(1, n):
        for step in masks(s):
            if step:
                p = s ^ step
                gain = r[p | (a & step)] + r[p | (b & step)] > r[p]+r[s]
                score[s] = max(score[s], score[p]+gain)
    return score[-1]


def pairs(r, a):
    full = len(r)-1
    b = full ^ a
    score = [0]*len(r)
    for s in range(1, len(r)):
        for x in bits(s):
            score[s] = max(score[s], score[s ^ x])
        for x in bits(s & a):
            for y in bits(s & b):
                p = s ^ x ^ y
                if r[s] == r[s ^ x] == r[s ^ y] == r[p]+1:
                    score[s] = max(score[s], score[p]+1)
    return score[-1]


def bits(s):
    while s:
        i = s & -s
        yield i
        s ^= i


def triangular(r, a):
    best = 0
    for basis, rank in enumerate(r):
        if rank != basis.bit_count() or rank != r[-1]:
            continue
        rows = basis & a
        targets = (len(r)-1) & ~(a | basis)
        nb = [sum(x for x in bits(rows) if r[basis ^ x ^ y] == rank)
              for y in bits(targets)]
        reach = {0: 0}
        for _ in range(rows.bit_count()):
            for mask, t in list(reach.items()):
                for x in nb:
                    z = mask | x
                    if z != mask:
                        reach[z] = max(reach.get(z, 0), t+1)
        best = max(best, max(reach.values()))
    return best


def check(r, a, field=False):
    b = len(r)-1-a
    lam = r[a]+r[b]-r[-1]
    p = pairs(r, a)
    assert p == slices(r, a) == triangular(r, a) == triangular(r, b)
    assert p <= lam
    if field:
        assert lam + 1 <= 3**p
    return p


if __name__ == '__main__':
    v = [vamos(set(i for i in range(8) if 1 << i & s)) for s in range(256)]
    for a in range(128):
        check(v, a)
    rng = Random(9372)
    for _ in range(300):
        n = rng.randint(2, 9)
        k = rng.randint(1, n)
        r, j = [binary([rng.randrange(1 << k) for _ in range(n)]) for _ in range(2)]
        a = rng.randrange(1 << n)
        p, q = check(r, a, True), check(j, a, True)
        diff = [x-y for x, y in zip(r, j)]
        assert p+1 <= (q+1)*(2*(max(diff)-min(diff))+1)
    print('128 Vamos cuts and 600 binary cuts, all three definitions')
