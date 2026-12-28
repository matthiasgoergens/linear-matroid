"""Direct rank scans for interval coupling and two possible completions."""
from collections import Counter
from functools import lru_cache
from random import Random
from check_profile_thinning import improving, scan, greedy, vamos

stats = Counter()


def check(rank, order, B, S, T, rng):
    R = B-S
    sub = [x for x in order if x in S|T]
    W = scan(rank,R,sub) - B
    U = B - (R | scan(rank,R,sub))
    O = improving(rank,order,B,set())
    first = improving(rank,[x for x in order if x not in R],S,R)
    local = improving(rank,sub,S,R)
    inv = {x:b for b,x in local.items()}
    assert set(inv)==W and local.keys()==U
    old_right = {x:b for b,x in O.items()}
    for b,x in local.items():
        assert order.index(first[b]) <= order.index(x)
        assert order.index(old_right[first[b]]) >= order.index(b)
    mark = {}
    for b,x in O.items():
        if b in S:
            assert order.index(first[b]) <= order.index(x)
            if first[b] in T:
                assert order.index(inv[first[b]]) >= order.index(b)
                mark[b] = x
    G = scan(rank,set(),order)
    fixed = B-U
    lift1 = scan(rank,set(),[x for x in order if x in B|W])
    lift2 = fixed | scan(rank,fixed,order)
    assert W <= lift1 and not (U & lift2)
    assert len(B-lift1)==len(lift2-B)==len(W)
    assert not (B-lift1)&G and lift2-B <= G
    miss = {x for x in W if rng.randrange(3)==0}
    D = B | (W-miss) | {x for x in order if rng.randrange(4)==0}
    approx = scan(rank,set(),[x for x in order if x in D])
    L,H,N,F = [improving(rank,order,A,set()) for A in
               (lift1,lift2,approx,R|W|(S-U))]
    for i in range(len(order)):
        for j in range(i+1,len(order)):
            def count(P):
                return sum(order.index(x)<=i and order.index(b)>=j for b,x in P.items())
            old,used = count(O),count(local)
            assert count(mark) <= used
            assert max(count(L),count(H)) + used <= old
            assert count(N) + used <= old + len(W-D)
            if j==i+1:
                assert count(F) + used == old
            stats['rectangle checks'] += 1
            stats['raw budget violations'] += count(F)+used>old
    stats['samples'] += 1


if __name__ == '__main__':
    rng = Random(9024)
    for i in range(3000):
        n = 8 if i%2 else rng.randrange(4,13)
        cols = [rng.randrange(1 << (n//2)) for _ in range(n)]
        @lru_cache(None)
        def r(s):
            return vamos(s) if i%2 else len(greedy(cols,(),s))
        def rank(s):
            return r(frozenset(s))
        order=rng.sample(range(n),n)
        B=scan(rank,set(),rng.sample(order,n))
        Z={x for x in order if rng.randrange(2)}
        check(rank,order,B,Z&B,Z-B,rng)
    cols=[1,2,1,3]
    rank=lambda s:len(greedy(cols,(),s))
    check(rank,list(range(4)),{2,3},{2},{1},rng)
    assert improving(rank,list(range(4)),{2,3},set()) == {2:0,3:1}
    assert improving(rank,list(range(4)),{1,3},set()) == {3:0}
    print(stats)
