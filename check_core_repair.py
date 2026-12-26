"""Check the two nested release procedures by direct rank queries.
The ordinary solver, joint forest and occurrence filter use direct scans.
"""
from collections import Counter
from functools import lru_cache
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy


def restrict(seq, keep):
    return [x for x in seq if x in keep]


def contract(r, fixed):
    base = r(fixed)
    return lambda a: r(fixed | a) - base


def dual(r, ground):
    base = r(ground)
    return lambda a: len(a) + r(ground - a) - base


def sample(labels, key, rng):
    heads = {v for v in sorted({key(i) for i in labels}) if rng.randrange(2)}
    return {i for i in labels if key(i) in heads}


def core(r, seq, rows, t, rng, stats):
    if not seq or not t:
        return scan(r, set(), seq)
    outside = set(seq) - rows
    C = scan(r, set(), restrict(seq,rows))
    S = sample(C, int, rng)
    F = core(contract(r,C-S), restrict(seq,S|outside), S, t-1, rng, stats)
    assert len(S-F) <= len(F & outside)
    stats['dependent cores'] += C != rows
    return release(r, restrict(seq,C|outside), C,S,F,int,t-1,rng,stats)


def release(r, seq, rows, S, F, key, t, rng, stats):
    outside = set(seq) - rows
    R = S-F
    for v in {key(i) for i in rows-S}:
        group = {i for i in rows-S if key(i) == v}
        restored = scan(r,rows-S-group,restrict(seq, S|outside|group))
        R |= group-restored
        stats['partial groups'] += 0 < len(group-restored) < len(group)
    fixed = (rows-R) | (F & outside)
    live = R | (outside-F)
    child = core(contract(r,fixed), restrict(seq, live), R, t, rng, stats)
    G = scan(r,set(),seq)
    assert G == fixed | child
    assert len(F & outside) + len(child & outside) == len(G & outside)
    stats['releases'] += 1
    return fixed | child


def trial(r, seq, B, key, rng, stats):
    A,X = B,set(seq)-B
    levels = []
    for j in range(5):
        levels.append((A,X))
        A,X = sample(A,key,rng),sample(X,key,rng)
    F = scan(r,B-A,restrict(seq,A|X))
    paid = 0
    slack = len(F & X) + len(A-F)
    for j in reversed(range(len(levels))):
        S,T = A,X
        A,X = levels[j]
        rank = contract(r,B-A)
        mid = release(rank,restrict(seq,A|T),A,S,F,key,j//2,rng,stats)
        rev = restrict(reversed(seq), A|X)
        G = (A|X)-release(dual(rank,A|X),rev,X,T,(A|T)-mid,key,j//2,rng,stats)
        assert len(mid & T) >= len(F & T) and len(A-G) >= len(A-mid)
        release_cost = len(mid & T) - len(F & T)
        restore_cost = len(A-G) - len(A-mid)
        unused = len(A-S) - (len(mid) - len(F))
        growth = len(G) - len(mid)
        assert unused >= 0 and growth >= 0
        assert len(A-mid) - len(S-F) == release_cost + unused
        assert len(G & X) - len(mid & T) == restore_cost + growth
        paid += release_cost + restore_cost
        slack += unused + growth
        F = G
    assert F == scan(r,set(),seq) and 2*paid + slack == len(F ^ B)
    stats["tight nonzero paths"] += paid > 0 and slack == 0


if __name__ == '__main__':
    rng = Random(19191)
    stats = Counter()
    for i in range(3000):
        n = 8 if i%3 == 0 else rng.randrange(4,18)
        cols = [rng.randrange(1 << (n//2)) for _ in range(n)]
        @lru_cache(None)
        def rank(s):
            return vamos(s) if i%3 == 0 else len(greedy(cols,set(),s))
        seq = rng.sample(range(n),n)
        B = {x for x in seq if rng.randrange(2)}
        keys = {x:(j//4,x in B) for j,x in enumerate(seq)}
        seq.sort(key=keys.get)
        trial(lambda s: rank(frozenset(s)),seq,B,keys.get,rng,stats)
    print(stats)
