"""Exact checks of random bit orders, layer savings and the K4 example."""
from itertools import combinations, permutations
from fractions import Fraction as F
from math import factorial
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy


def check(rank, p, masks):
    k = len(masks)
    e = set(p)
    g = scan(rank, set(), p)
    bits = {x: tuple(x in a for a in masks) for x in p}
    levels = [{x for x in p if sum(bits[x]) >= j} for j in range(k+2)]
    chain = sum(rank(s)-len(g & s) for s in levels)
    saving = sum(rank(a)-len(g & a) for a in masks)-chain
    local = 0
    for j in range(k+1):
        d,t = levels[j:j+2]
        s = sum(rank(t | (d & a))-rank(t) for a in masks)-j*(rank(d)-rank(t))
        assert s >= 0
        local += s
    assert local <= saving
    losses = []
    for perm in permutations(range(k)):
        # Earlier moves get higher priority. Final ties retain their original order.
        order = sorted(p, key=lambda x: (sum(bits[x]), *(bits[x][i] for i in perm)),
                       reverse=True)
        losses.append(len(g-scan(rank,set(),order)))
    h = [0,0,F(1,2),F(2,3)][min(k,3)] + sum(F(1,i) for i in range(4,k+1))
    assert F(sum(losses),factorial(k)) <= chain + h*local
    return losses


def tetrahedron():
    edges = list(combinations(range(4),2))
    cols = [2**i + 2**j for i,j in edges]
    rank = lambda s: len(greedy(cols, (), s))
    masks = [{e for e, pair in enumerate(edges) if v not in pair} for v in range(4)]
    p = [edges.index(pair) for pair in [(0,1),(1,2),(2,3),(0,2),(0,3),(1,3)]]
    g = scan(rank,set(),p)
    assert len(g - scan(rank,set(),p[::-1])) == 3
    assert sum(rank(a)-len(g & a) for a in masks) == 2
    assert max(check(rank,p,masks)) == 2


if __name__ == '__main__':
    tetrahedron()
    rng = Random(781)
    for t in range(1000):
        n = 8 if t%2 else rng.randint(3,16)
        cols = [rng.getrandbits(n//2) for _ in range(n)]
        rank = vamos if t%2 else lambda s: len(greedy(cols, (), s))
        p = rng.sample(range(n),n)
        masks = [{x for x in p if rng.randrange(2)} for _ in range(rng.randint(1,5))]
        check(rank,p,masks)
    print('K4 and 1000 binary and Vamos cases, averaging every bit permutation')
