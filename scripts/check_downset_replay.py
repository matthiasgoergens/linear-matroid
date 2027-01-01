"""Exhaust samples on random small ordered binary instances, including noisy proposals."""
from itertools import combinations
from random import Random

rng = Random(1782)


def extend(space, items):
    space = set(space)
    for x in items:
        if x not in space:
            space |= {x ^ v for v in space}
    return space


def check(m):
    # Keys in true order, public partial order, and a fixed last packet m.
    pred = []
    for i in range(m):
        a = {i}
        for j in range(i):
            if rng.random() < .27:
                a.update(pred[j])
        pred.append(a)
    groups, col = [], []
    for i in range(m+1):
        start = len(col)
        col += [rng.randrange(64) for _ in range(rng.randrange(1,4))]
        groups.append(list(range(start,len(col))))
    topo = []
    while len(topo) < m:
        topo.append(rng.choice([i for i in range(m) if i not in topo and pred[i] <= set(topo)|{i}]))
    def compress(S):
        clock = [min([s for s in S if i in pred[s]]+[m]) for i in range(m)] + [m]
        order = sorted(topo+[m],key=clock.__getitem__)
        for j in range(m):
            assert all(order.index(i) <= order.index(j) for i in pred[j])
        for s in S:
            assert {i for i in range(m) if clock[i] < s} == set().union(*(pred[t] for t in S if t<s))
        return order,clock

    def solve(order,C):
        space = extend({0}, [col[j] for j in C])
        wins = set()
        for i in order:
            for j in groups[i]:
                if col[j] not in space:
                    wins.add(j)
                    space = extend(space, [col[j]])
        return wins

    true = list(range(m+1))
    full = solve(true,set())
    proposed = solve(topo+[m],set())
    C = {x for x in proposed if rng.random() < .8}
    answer = solve(true,C)
    assert answer <= full
    residual = len(answer)
    samples = hits = mass = costs = 0
    for k in range(m+1):
        for S in combinations(range(m),k):
            Q,clock = compress(S)
            W = solve(Q,set())
            F = solve(Q,C)
            assert len((W-C)^F) == len(C-W)
            costs += len(C-W)
            B = extend({0},[col[j] for j in C])
            keep = []
            for x in range(m):
                A = extend(B, [col[j] for i in range(m) if clock[i]<x for j in groups[i]])
                X = [col[j] for i in pred[x] for j in groups[i]]
                inc = len(extend(A,X)).bit_length() - len(A).bit_length()
                mass += inc
                if x in S:
                    hits += inc
                    assert inc == sum(j in F for i in range(m) if clock[i]==x for j in groups[i])
                if inc:
                    keep.append(x)
            Q2,_ = compress(keep)
            assert solve(Q2,C) == answer
            aux = solve(Q2,set())
            assert len(aux ^ full) <= 2*(len(C-full)+len(C-aux))
            samples += 1
    assert mass == 2*hits <= 2*samples*residual
    return samples, costs


if __name__ == '__main__':
    results = [check(m) for m in range(1,8) for _ in range(30)]
    print("samples, total false proposals on sampled orders:", *(sum(col) for col in zip(*results)))
