"""Test the window injection independently by enumerating all legal squares."""
from itertools import combinations
from random import Random
from check_witness_cut import greedy


def check(v, q, pred, rng):
    n = len(v)
    p = list(range(n))
    H = set(greedy(v))
    G = {q[i] for i in greedy([v[x] for x in q])}
    F = [s.copy() for s in pred]
    Y = set(p)-H
    for y in Y:
        F[y].update(x for x in H if len(list(greedy([v[i] for i in H-{x}]+[v[y]]))) == len(H))
    for i in p:
        F[i] = F[i].union(*(F[j] for j in F[i]))

    def order():
        t = []
        while len(t) < n:
            t.append(rng.choice([i for i in p if i not in t and F[i] <= set(t)]))
        return t

    b = {z: order() for z in H}
    triples = set()
    for mask in range(1 << n):
        s = {i for i in p if mask >> i & 1}
        if any(not pred[i] <= s for i in s):
            continue
        span = {0}
        for i in s:
            span |= {u ^ v[i] for u in span}
        front = {i for i in p if i not in s and pred[i] <= s and v[i] not in span}
        for y in front & Y:
            for x in front & H:
                if v[x] ^ v[y] not in span or q.index(y) >= q.index(x):
                    continue
                for z in H & F[y]:
                    if q.index(z) < q.index(x):
                        continue
                    if all(b[z].index(i) < b[z].index(y) for i in s if i == z or z in F[i]):
                        triples.add((x, y, z))
    for size in range(1, len(H)+1):
        for subset in combinations(H, size):
            S = set(subset)
            # Test the stronger statement with the actual attaining row.
            edges = set()
            for y in Y:
                if S & F[y]:
                    z = max(S & F[y], key=q.index)
                    edges.update((x, y) for x in S-G if (x, y, z) in triples)

            def match(todo, free):
                if not todo:
                    return True
                x = min(todo)
                return any((x, y) in edges and match(todo-{x}, free-{y}) for y in free)
            assert match(S-G, Y)
    return H, G, Y, F, triples


def family(a):
    r = 8*a+1
    H = [1 << i for i in range(r)]
    E = [H[:3*a], H[3*a:6*a]]
    G = [H[6*a:7*a], H[7*a:8*a]]
    h = H[-1]
    u = list(map(sum, E))
    bridge = sum(H)
    copies = E[0][1:] + E[1][1:]
    z = G[0]+G[1]
    assert len(list(greedy(u+z+[bridge]+copies))) == r
    winners = list(greedy(u+z+E[0]+E[1]+[bridge]+copies+z+[h]))
    assert len(winners) == r
    assert len([i for i in winners if 2+2*a <= i < 2+8*a]) == 6*a-2
    for i in range(2):
        for j, g in enumerate(G[i]):
            for x in E[1-i][3*j:3*j+3]:
                # Contract the bridge, all coordinates except x,g and the required u_i.
                s = [bridge, u[i]] + [v for v in H if v not in (x, g)]
                assert len(list(greedy(s))) == r-1
                assert all(len(list(greedy(s+[v]))) == r for v in (x, g))
            assert not any(g & v for v in H+u+z+copies if v != g)
    assert len(list(greedy(H[:-1]+[bridge]))) == r


if __name__ == '__main__':
    rng = Random(93)
    for _ in range(2000):
        n = rng.randrange(2, 10)
        q = rng.sample(range(n), n)
        pred = [{j for j in range(i) if q.index(j) < q.index(i) and rng.random() < .5}
                for i in range(n)]
        check([rng.randrange(32) for i in q], q, pred, rng)
    for a in (1, 3, 32, 64):
        family(a)
    print('2000 random instances and 4 family sizes passed')
