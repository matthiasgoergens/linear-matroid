"""Check the prefix argument and Hall test independently on small binary inputs."""
from itertools import combinations
from random import Random
from check_witness_cut import greedy


def check(v, q, pred, rng):
    n = len(v)
    H = set(greedy(v))
    Y = set(q)-H
    G = {q[i] for i in greedy([v[x] for x in q])}
    F = [s.copy() for s in pred]
    for y in Y:
        F[y].update(x for x in H if len(list(greedy([v[i] for i in H-{x}]+[v[y]]))) == len(H))
    for i in range(n):
        F[i] = F[i].union(*(F[j] for j in F[i]))

    def span(s):
        a = {0}
        for i in s:
            a |= {u ^ v[i] for u in a}
        return a

    possible = {x: set() for x in H}
    for mask in range(1 << n):
        s = {i for i in q if mask >> i & 1}
        if any(not pred[i] <= s for i in s):
            continue
        vals = span(s)
        front = {i for i in q if i not in s and pred[i] <= s and v[i] not in vals}
        for x in H & front:
            possible[x].update(y for y in Y & front if q.index(y) < q.index(x)
                               and v[x] ^ v[y] in vals)
    hits = {x: {y for y in possible[x] if x in F[y]} for x in H}
    singles = [next(iter(hits[x])) for x in H-G if len(hits[x]) == 1]
    assert len(singles) == len(set(singles))
    for _ in range(4):
        order = []
        while len(order) < n:
            order.append(rng.choice([x for x in q if x not in order and F[x] <= set(order)]))
        triggers = set()
        for x in H-G:
            prefix = set()
            for y in order:
                if q.index(y) < q.index(x):
                    prefix.add(y)
                if v[x] in span(prefix):
                    assert y in possible[x] and hits[x] & prefix and y not in triggers
                    triggers.add(y)
                    break
            else:
                raise AssertionError('missing drop')

    # Every error subset must pass the Hall inequality if the delay
    # constraints are acyclic, even with external hits exempted.
    for k in range(1, len(H-G)+1):
        for rows in combinations(H-G, k):
            paid = set().union(*(hits[x] for x in rows))
            if len(paid) >= k:
                continue
            arcs = [s.copy() for s in F]
            for x in rows:
                for u in hits[x]:
                    arcs[u].update(possible[x]-paid)
            done = set()
            while more := {i for i in q if i not in done and arcs[i] <= done}:
                done |= more
            assert len(done) < n


def family(a):
    r = 8*a+2
    H = [1 << j for j in range(r)]
    E = [H[:3*a], H[3*a:6*a]]
    D = [H[6*a:7*a], H[7*a:8*a]]
    U = list(map(sum, E))
    Z = D[0]+D[1]
    C = [H[-2+i]+Zsum+U[1-i] for i, Zsum in enumerate(map(sum, D))]
    copies = E[0][1:]+E[1][1:]
    assert len(list(greedy(U+Z+C+copies))) == r
    win = list(greedy(U+Z+Z+E[0]+E[1]+C+copies+H[-2:]))
    assert sum(2+4*a <= i < 2+10*a for i in win) == 6*a-2
    for i in range(2):
        mask = U[i]
        # Every input column either lies on E_i or projects to zero or u_i.
        assert all(v & mask in (0, mask, v) for v in H+U+Z+C+copies)
        for j, g in enumerate(D[i]):
            for x in E[1-i][3*j:3*j+3]:
                s = [C[i], U[i]] + [v for v in H if v not in (x, g)]
                assert len(list(greedy(s))) == r-1
                assert all(len(list(greedy(s+[v]))) == r for v in (x, g))


if __name__ == '__main__':
    rng = Random(283)
    for _ in range(2000):
        n = rng.randrange(2, 10)
        q = rng.sample(range(n), n)
        pred = [{j for j in range(i) if q.index(j) < q.index(i) and rng.random() < .35}
                for i in range(n)]
        check([rng.randrange(32) for _ in q], q, pred, rng)
    for a in (1, 3, 32, 64):
        family(a)
    print('2000 prefix and Hall checks and 4 binary family sizes passed')
