"""Exact tail checks for private copies and split samples. Use integer counts."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
from random import Random
from check_split_sample import subsets
from check_boundary import greedy
from check_batch_repair import vamos


def private():
    cases = 0
    for edges in combinations_with_replacement(range(16), 4):
        # Four witnesses on four fair coins, up to witness permutation.
        unions = [0]
        poly = [1]
        for e in edges:
            unions += [u | e for u in unions]
            fail = (1 << e.bit_count()) - 1
            poly = [x*fail+y for x,y in zip(poly+[0],[0]+poly)]
        hist = Counter(max(j.bit_count()-(u & ~s).bit_count()
                           for j,u in enumerate(unions)) for s in range(16))
        for t in range(1,5):
            assert sum(hist[i] for i in range(t,5))*sum(poly) >= 16*sum(poly[t:])
        cases += 1
    return cases


def splits(n, rank, order, proposals=None, sharp=False):
    E = frozenset(range(n))
    sets = list(subsets(E))
    r = {s: rank(set(s)) for s in sets}

    def solve(C,U):
        W = C
        for x in order:
            if x in U and r[W | {x}] > r[W]:
                W = W | {x}
        return W-C

    G = solve(frozenset(),E)
    count = 0
    for X in sets if proposals is None else proposals:
        d = r[X]-len(G & X)
        if not d:
            continue
        A = solve(frozenset(),X)
        B = solve(X,E)
        left = [1+sum(r[(A-{a}) | {x}] == r[X] for x in X-A) for a in A]
        right = [1+sum(r[X | (B-{y}) | {z}] == r[E] for y in B) for z in E-X-B]
        hist = Counter()
        for S in sets:
            C = X-S
            W = solve(C,X | S)
            hist[r[X]-r[C]-len(W & X)] += 1
        for a in range(1,max(left)+1):
            for c in range(1,max(right)+1):
                m = d-sum(x>a for x in left)-sum(y>c for y in right)
                if m <= 0:
                    continue
                den = 1 << (a+c)
                for t in range(1,m+1):
                    observed = sum(v for k,v in hist.items() if k>=t)*den**m
                    target = (1 << n)*sum(comb(m,i)*(den-1)**(m-i) for i in range(t,m+1))
                    assert observed >= target
                    if sharp:
                        assert observed == target
                    count += 1
    return count


if __name__ == '__main__':
    rng = Random(497)
    total = splits(8,vamos,rng.sample(range(8),8))
    for _ in range(40):
        cols = [rng.randrange(16) for _ in range(7)]
        total += splits(7,lambda s: len(greedy(cols, (), s)),rng.sample(range(7),7))
    for a in range(1,5):
        for c in range(1,5):
            cols = [(1 << i) for i in range(c)]+[(1 << c)-1]*a
            total += splits(a+c,lambda s: len(greedy(cols, (), s)),range(a+c),
                            [frozenset(range(c,a+c))],True)
    print(private(), 'witness families,', total, 'positive split tail bounds')
