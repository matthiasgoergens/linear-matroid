"""Verify a fixed legal elimination plan against exact greedy and exact covers."""
from itertools import combinations, permutations
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy


def plans(rank, contracted, B, X, rng=None):
    edges = [(b,x) for b in B for x in X
             if rank(contracted | (B-{b}) | {x}) == len(contracted)+len(B)]
    if not edges:
        yield [], B
        return
    for b,x in edges if rng is None else [rng.choice(edges)]:
        Y = [i for i,j in edges if j == x and i != b]
        Z = [j for i,j in edges if i == b and j != x]
        reciprocal = [(x,z) for z in Z] + [(y,b) for y in Y]
        separate = [(b,z) for z in Z] + [(y,x) for y in Y] + [(y,z) for y in Y for z in Z]
        choices = [reciprocal, separate]
        for rest, final in plans(rank, contracted | {x}, B-{b}, X-{x}, rng):
            for tests in choices if rng is None else [rng.choice(choices)]:
                yield [(b,x,tests)] + rest, final


def cover(edges):
    if not edges:
        return 0
    return 1 + min(cover([e for e in edges if v not in e]) for v in edges[0])


def check(rank, order, plan, final):
    key = order.index
    truth = scan(rank, set(), order)
    good = set()
    bad = []
    for b,x,tests in plan:
        bad.extend((u,v) for u,v in tests if key(u)>key(v))
        good.add(min(b,x,key=key))
        k = cover(bad)
        assert len(good-truth) <= 3*k
    assert len((good | final)-truth) <= 3*cover(bad)
    return len(bad), cover(bad), len((good | final)-truth)


if __name__ == '__main__':
    count = 0
    for mask in range(64):
        cols = [1,2,4,mask & 7, mask >> 3]
        table = {frozenset(s): len(greedy(cols, (), s))
                 for i in range(6) for s in combinations(range(5), i)}
        def rank(s):
            return table[frozenset(s)]
        for plan, final in plans(rank,set(),{0,1,2},{3,4}):
            for order in permutations(range(5)):
                check(rank, order, plan, final)
                count += 1
    print(count, 'binary cases')
    rng = Random(27)
    for _ in range(1000):
        E = set(range(8))
        B = scan(vamos, set(), rng.sample(range(8),8))
        plan, final = next(plans(vamos,set(),B,E-B,rng))
        check(vamos, rng.sample(range(8),8), plan, final)
    print('1000 Vamos cases')
