"""Compare rank rectangles, simultaneous reciprocal elimination and greedy."""
from itertools import combinations, permutations
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy


def profile(rank, C, X, Y):
    B = set(Y)
    result = set()
    for i, x in enumerate(X):
        u = C | set(X[:i])
        for j, b in enumerate(Y):
            a = u | (B-set(Y[:j+1]))
            if rank(a | {x}) > rank(a):
                result.add((x,b))
                break
    assert len({b for x,b in result}) == len(result)
    for i in range(len(X)+1):
        for j in range(len(Y)+1):
            assert (rank(C | set(X[:i]) | set(Y[j:])) - len(C) - len(Y[j:])
                    == sum(x in X[:i] and b in Y[:j] for x,b in result))
    return result


def check(rank, B, order):
    pos = order.index
    X = [x for x in order if x not in B]
    Y = [b for b in reversed(order) if b in B]
    C = set()
    P = profile(rank, C, X, Y)
    chosen = {(x,b) for x,b in P if pos(x) < pos(b)}
    G = scan(rank, set(), order)
    assert G == (B-{b for x,b in chosen}) | {x for x,b in chosen}
    height = {}
    for x,b in sorted(chosen, key=lambda p: pos(p[0])):
        height[x,b] = 1 + max((h for (u,v),h in height.items()
                              if pos(v) > pos(b)), default=0)
    rounds = 0
    while chosen:
        E = {(x,b) for x in X for b in Y if
             rank(C | (set(Y)-{b}) | {x}) == len(B)}
        reciprocal = {(x,b) for x,b in E if pos(x) < pos(b) and
                      not any((v == b and pos(u) < pos(x)) or
                              (u == x and pos(v) > pos(b)) for u,v in E)}
        assert reciprocal and reciprocal <= chosen
        for x,b in sorted(reciprocal):
            C.add(x)
            X.remove(x)
            Y.remove(b)
            P.remove((x,b))
            chosen.remove((x,b))
            assert P == profile(rank, C, X, Y)
        rounds += 1
    assert rounds <= max(height.values(), default=0)
    assert G == C | set(Y)


if __name__ == '__main__':
    for mask in range(64):
        cols = [1, 2, 4, mask & 7, mask >> 3]
        table = {frozenset(s): len(greedy(cols, (), s))
                 for i in range(6) for s in combinations(range(5), i)}
        for order in permutations(range(5)):
            check(lambda a: table[frozenset(a)], {0, 1, 2}, order)
    rng = Random(971)
    for _ in range(1000):
        check(vamos, scan(vamos, set(), rng.sample(range(8),8)), rng.sample(range(8),8))
    print('7680 binary orders and 1000 Vamos cases passed')
