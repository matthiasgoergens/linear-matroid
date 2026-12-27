"""Small exact checks for partial-order contraction costs."""
from random import Random
from check_release_context import subsets
from check_batch_repair import scan, vamos
from check_boundary import greedy


def check(rank, E, C, X, P):
    A = {x: P[x]-X for x in X}
    def cl(S):
        return {x for x in E if rank(S | {x}) == rank(S)}
    flats = [cl(C | a) for a in A.values()]
    nested = all(a <= b or b <= a for a in flats for b in flats)
    shields = [W | C for W in subsets(E-C)
               if all(x in cl(C | W | A[x]) for x in X)]
    val = min(rank(W)-rank(C) for W in shields)
    # Dynamic program over ideals, max external wins in an extension.
    best = {frozenset(): 0}
    for S in sorted(subsets(E), key=len):
        if S not in best:
            continue
        for y in E-S:
            if P[y] <= S:
                T = S | {y}
                best[T] = max(best.get(T, 0), best[S]+int(y in X and y not in cl(C | S)))
    assert best[E] <= val
    if nested:
        assert best[E] == val
    return nested, val-best[E]


if __name__ == '__main__':
    rng = Random(720)
    E = frozenset(range(8))
    count = 0
    for j in range(250):
        cols = [rng.randrange(16) for _ in E]
        rank = vamos if j % 2 else lambda S: len(greedy(cols, (), S))
        order = rng.sample(sorted(E), len(E))
        C = {i for i in E if rng.randrange(6) == 0}
        X = {i for i in E if rng.randrange(2)}
        P = {}
        for i, x in enumerate(order):
            P[x] = {y for y in order[:i] if rng.randrange(3) == 0}
            P[x] |= set().union(*(P[y] for y in P[x]))
        nested, _ = check(rank, E, C, X, P)
        count += nested
        hits = scan(rank, C, order) & X
        for W in subsets(E-C):
            dropped = hits-scan(rank, C | W, order)
            assert len(dropped) <= rank(C | W)-rank(C)
    pairs = lambda S: len({x % 4 for x in S})
    P = {i: set() if i < 4 else set(range(4))-{i-4} for i in E}
    assert check(pairs, E, set(), set(range(4, 8)), P) == (False, 3)
    print('250 partial orders,', count, 'nested-flat cases, and the four-pair gap')
