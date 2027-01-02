"""Direct rank comparisons for the abstract endpoint search."""
from random import Random
from functools import lru_cache
from rank_pair import solve, masks, table
from table_route import build
from check_batch_repair import vamos
from check_pair_field import instance


def check(k, p, rng):
    rows = instance(k, p, rng)
    vectors = rows + [[int(i == j) for i in range(k)] for j in range(k)]
    vectors.extend([[rng.randrange(p) for _ in range(k)] for _ in range(7)])
    @lru_cache(None)
    def rank(s):
        piv = {}
        for label in s:
            v = vectors[label]
            for j,a in enumerate(v):
                if not v[j]:
                    continue
                if j not in piv:
                    piv[j] = [u * pow(v[j], -1, p) % p for u in v]
                    break
                v = [(b - v[j]*c) % p for b,c in zip(v,piv[j])]
        return len(piv)
    def rk(s):
        return rank(frozenset(s))
    dates = list(range(k+1,2*k+1))
    ids = list(range(k+1))
    targets = list(range(len(vectors)))
    verify(rk, dates, ids, targets, rng)
    rank.cache_clear()


def verify(rk, dates, ids, targets, rng, detailed=False):
    k = len(dates)
    least = lambda q: [min(s, key=dates.index) for s in q]
    greatest = lambda q: [max(s, key=dates.index) for s in q]
    ans = solve(rk, set(dates), ids, targets, least, greatest, rng)

    def score(x, a, b):
        for j in range(1, k+1):
            s = {a,b,*dates[j:]}
            if rk(s | {x}) > rk(s):
                return j
        return k+1
    for x,(a,b) in enumerate(ans):
        got = score(x,a,b)
        assert got == max(score(x,u,v) for u in ids for v in ids if u <= v), (x,a,b,dates)
    if detailed:
        data = table(rk, set(dates), ids, least)
        tree,_ = build(data, ids, dates, least, greatest, rng)
        edge = {j:(a,b) for a,b,j in tree}
        jobs = [(x,z) for x in targets for z in ids]
        checks = masks(rk, set(dates), ids, data, edge, jobs, least)
        for (x,z), mask in zip(jobs,checks,strict=True):
            best = max(score(x,z,b) for b in ids)
            if score(x,z,ids[0]) > k: continue
            for j in range(1,k+1):
                good = {b for b in ids if not mask[b].intersection(dates[:j])}
                if good:
                    b = next(iter(good))
                    assert good == {c for c in ids if all(data[b][i] == data[c][i]
                                                         for i in dates[:j])}
                if j < best and score(x,z,ids[0]) <= j:
                    assert good == {b for b in ids if score(x,z,b)>j}
            select = max(ids, key=lambda b: min([dates.index(j) for j in mask[b]]+[k]))
            assert score(x,z,select) == best


def extension(rng):
    # Freely add one point on each of three lines through a basis unit.
    a = rng.sample(range(8),4)
    while vamos(a) != 4:
        a = rng.sample(range(8),4)
    @lru_cache(None)
    def rank(s):
        extra = s - set(range(8))
        if not extra:
            return vamos(s)
        b = max(extra)
        t = s - {b}
        return min(rank(t)+1,rank(t | {a[0],a[b-7]}))
    def rk(s):
        return rank(frozenset(s - {11}))
    verify(rk, a, [11,a[0],8,9,10], range(12), rng, True)
    rank.cache_clear()


if __name__ == '__main__':
    rng = Random(10234)
    for _ in range(100):
        extension(rng)
    print("passed 100 Vamos extensions")
    for p in (2,3,5):
        for _ in range(100):
            check(rng.randrange(2,10), p, rng)
        print('passed 100 rank instances over GF', p)
