"""Exact rational tests for mask price charging and partial cell predictions."""
from itertools import product
from random import Random
from collections import Counter
from fractions import Fraction as F
from check_batch_repair import scan, vamos
from check_boundary import greedy


def check(rank, p, masks, rng):
    k = len(masks)
    key = lambda x: tuple(int(x in a) for a in masks)
    cells = {key(x): {y for y in p if key(y) == key(x)} for x in p}
    cap = sum(map(rank, masks))
    slack = lambda g: cap-sum(len(g & a) for a in masks)
    off = {c: rng.randrange(6) for c in cells}
    runs = {}
    totals = Counter()
    bill = 0
    for z in product(range(3), repeat=k):
        score = {c: off[c]+sum(x*y for x,y in zip(c,z)) for c in cells}
        order = sorted(p, key=lambda x: -score[key(x)])
        g = scan(rank, set(), order)
        runs[z] = g
        totals.update(g)
        bill += slack(g)
    m = len(runs)
    var = sum(t*(m-t) for t in totals.values())
    assert var <= 2*bill*m
    assert sum((t % m)*(m-t % m) for t in
               (sum(totals[x] for x in a) for a in cells.values())) <= var
    for z, g in runs.items():
        for i,a in enumerate(masks):
            z2 = z[:i]+(2,)+z[i+1:]
            assert len(runs[z2]-g) == len(runs[z2]&a)-len(g&a)
    ground = set(p)
    def solve(prev, part):
        return scan(rank,prev,(x for x in p if x in part))
    g = solve(set(),ground)
    layered = set()
    failures = []
    for j in range(k+1):
        blocks = [a for c,a in cells.items() if sum(c) == j]
        prev = set().union(*(a for c,a in cells.items() if sum(c) > j))
        e = set().union(*blocks)
        r = lambda a: rank(prev | a)-rank(prev)
        def val(s):
            return r(s)+r(e-s)-r(e)
        left = set()
        while True:
            a = next((a for a in blocks if val(left^a)>val(left)),None)
            if a is None:
                break
            left ^= a
        right = e-left
        truth = solve(prev,e)
        layered |= truth
        b = solve(prev,left) | solve(prev | left,right)
        c = solve(prev,right) | solve(prev | right,left)
        s = sum(r(a & e) for a in masks)-j*r(e)
        different = sum(len(a&b) != len(a&c) for a in blocks)
        assert different <= 12*s
        for t in [F(1,2),F(1,3),F(1,5)]:
            frac = [((1-t)*len(a&b)+t*len(a&c))%1 for a in blocks]
            assert sum(u*(1-u) for u in frac) <= 2*s
        widths = []
        errors = 0
        for a in blocks:
            side = right if a <= left else left
            pred = solve(prev | side,a)
            assert a&b&c <= pred
            first, last = solve(prev,a), solve(prev | (e-a),a)
            assert last <= pred <= first and last <= (truth & a) <= first
            widths.append(r(a)+r(e-a)-r(e))
            errors += len(pred ^ (truth & a))
            if pred != truth & a:
                assert len(a&b) != len(a&c)
                failures.append(a)
        top = sum(sorted(widths, reverse=True)[:12*s])
        assert errors <= top and 2*val(left) <= top
        cuts = [(val(set().union(*(a for a,i in zip(blocks,bits) if i))),
                 -sum(bits)) for bits in product(range(2),repeat=len(blocks))]
        best, negsize = max(cuts)
        assert 2*best <= top and -negsize <= min(best,12*s)
        assert best <= sum(2*s//i for i in range(1,min(k,2*s)+1))
        assert top == min(12*s*t + sum(max(0,w-t) for w in widths)
                          for t in [0]+widths)
    assert len(failures)+2*len(g-layered) <= 12*slack(g)


if __name__ == '__main__':
    rng = Random(917)
    for i in range(500):
        n = 8 if i%2 else rng.randint(3,13)
        cols = [rng.getrandbits(n//2) for _ in range(n)]
        rank = vamos if i%2 else lambda s: len(greedy(cols, (), s))
        p = rng.sample(range(n),n)
        masks = [{x for x in p if rng.randrange(2)} for _ in range(rng.randint(1,4))]
        check(rank,p,masks,rng)
    print("500 binary and Vamos cases, full ternary price grids and partial cell predictions")
