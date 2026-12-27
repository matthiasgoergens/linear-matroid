"""Test payment and rounding on all thresholds using arbitrary feasible votes."""
from random import Random
from check_witness_window import check, greedy


def votes(q, rng, H, G, Y, F, triples):
    # check() supplies only the triples with x <= z. These suffice even
    # for the weaker vote feasibility test here, by the window injection.
    def sample():
        return {x for x in H if rng.randrange(2)}

    marked = sample()
    depth = rng.randint(1, 3)
    overflow, slots = set(), {}
    for y in Y:
        active = sorted((x for x in F[y] & H if q.index(x) > q.index(y)),
                        key=q.index, reverse=True)
        for i, z in enumerate(active):
            if i == depth:
                overflow.add(y)
                break
            slots[y, z] = {x for x in H if (x, y, z) in triples}
            if z in marked:
                break

    T = 12
    l, r = {x: 0 for x in H}, {x: 0 for x in H}
    hits = {slot: 0 for slot in slots}
    for _ in range(T):
        L, R = sample(), sample()-marked
        for x in L:
            l[x] += 1
        for z in R:
            r[z] += 1
        for (y, z), partners in slots.items():
            if z not in R and partners-L:
                hits[y, z] += 1
    for s in range(1, T):
        paid = overflow | {y for (y, z), v in hits.items() if v > s}
        discarded = 0
        for t in range(1, T-s+1):
            W = {x for x in H if l[x] < t and r[x] < T-s+1-t}
            assert len(W-G) <= len(paid)
            discarded += len(H-W)
        assert discarded <= sum(l.values()) + sum(r.values())


def family(a):
    n = 8*a+2
    H = [1 << j for j in range(n)]
    E = [H[:3*a], H[3*a:6*a]]
    D = [H[6*a:7*a], H[7*a:8*a]]
    U = list(map(sum, E))
    Z = D[0]+D[1]
    C = [H[-2+i]+sum(D[i])+U[1-i] for i in range(2)]
    copies = E[0][1:]+E[1][1:]
    assert len(list(greedy(U+Z+C+copies))) == n
    win = list(greedy(U+Z+E[0]+E[1]+C+copies+Z+H[-2:]))
    assert sum(2+2*a <= i < 2+8*a for i in win) == 6*a-2
    for i in range(2):
        assert not C[i] & U[i]
        for j, g in enumerate(D[i]):
            assert C[i] & g and not C[1-i] & g
            for x in E[1-i][3*j:3*j+3]:
                s = [C[i], U[i]] + [v for v in H if v not in (x, g)]
                assert len(list(greedy(s))) == n-1
                assert all(len(list(greedy(s+[v]))) == n for v in (x, g))


if __name__ == '__main__':
    rng = Random(137)
    for _ in range(2000):
        n = rng.randrange(2, 10)
        q = rng.sample(range(n), n)
        pred = [{j for j in range(i) if q.index(j) < q.index(i) and rng.random() < .4}
                for i in range(n)]
        votes(q, rng, *check([rng.randrange(32) for _ in q], q, pred, rng))
    for a in (1, 3, 32, 64):
        family(a)
    print('2000 random vote tests and 4 binary family sizes passed')
