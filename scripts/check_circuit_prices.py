"""Exhaust small order families, then probe and nominate at alternative bases."""
from itertools import combinations, permutations
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_price_chain import solve


def subsets(E):
    return (set(z) for j in range(len(E)+1) for z in combinations(E, j))


def experiment(n, rank, k, rng):
    E = set(range(n))
    bases = [set(b) for b in combinations(E, rank(E)) if rank(set(b)) == len(b)]
    graphs = {tuple(sorted(A)): {y: {x for x in A if rank(A-{x} | {y}) == len(A)}
                                 for y in E-A} for A in bases}
    counts, table, tested = {}, {}, set()
    for order in permutations(range(n)):
        B = scan(rank, set(), order)
        key = tuple(sorted(B))
        N = graphs[key]
        T = {y: set(sorted(a, key=order.index)[-k:]) for y, a in N.items()}
        c = tuple(sum(x in a for a in T.values()) for x in key)
        assert counts.setdefault((key, c), T) == T
        graph = (key, c)
        active = {y for y in N if len(T[y]) == k}
        incoming = {y: {z for z in active-{y} if T[z] & N[y]} for y in active}
        indep = [I for I in subsets(active) if all(not I & incoming[y] for y in I)]
        alpha = max(map(len, indep))
        if graph not in tested:
            tested.add(graph)
            for I in indep:
                W = set().union(*(T[y] for y in I))
                assert len(W) == k*len(I)
                for X in subsets(W | I):
                    assert rank((B-W) | X) - len(B-W) == sum(
                        min(k, len(X & (T[y] | {y}))) for y in I)
        p = [0]*n
        ends = {y: 1+max(map(order.index, T[y])) for y in active}
        while active:
            j = min(active, key=ends.get)
            d = len(incoming[j] & active)
            assert sum(len(incoming[y] & active) <= d for y in active) <= alpha*(2*d+1)
            drop = {j} | (incoming[j] & active)
            for y in drop:
                p[y] = ends[j]
                assert min(map(order.index, T[y])) < p[y] <= ends[y]
            active -= drop
        edges = [(x, y) for y in N for x in N[y]-T[y]]
        for x in B:
            p[x] = min((p[y] for z, y in edges if z == x), default=n)
        assert all(order.index(x) < p[x] <= p[y] <= order.index(y) for x,y in edges)
        table[order] = tuple(p), edges

    trials = 0
    different = nonempty = 0
    for order in rng.sample(list(table), min(len(table), 75)):
        truth = scan(rank, set(), order)

        def audit(known, bad):
            nonlocal trials, different, nonempty
            for Z in sorted(subsets(E), key=len):
                if len(Z) > len(bad):
                    raise AssertionError('true witness was feasible')
                for A in bases:
                    N = graphs[tuple(sorted(A))]
                    rows = E-A-Z
                    if any(sum((x,y) not in known for x in N[y]-Z) > k for y in rows):
                        continue
                    trials += 1
                    different += A != truth
                    nonempty += bool(Z)
                    H = A & Z
                    h0, score = len(H), 0

                    def dual(S):
                        return len(S) + rank(E-S) - len(A)

                    for i in range(k+1):
                        reps = {max((N[y]-H) | {y}, key=order.index): y for y in rows}
                        W = set(reps)
                        frozen = E-A-set(reps.values())
                        assert scan(dual, frozen, [x for x in reversed(order) if x not in H]) == W
                        projected = scan(dual, frozen, reversed(order))
                        assert projected <= E-truth
                        assert projected <= W | H
                        score = max(score, len(W)-3*len(H))
                        H |= W & A
                    assert W == rows
                    assert len(rows) <= 4**k*(3*h0+score)
                    return
            raise AssertionError('no candidate')

        solve(order, table, rng.sample(range(n), n), rng.choice([1,2,4]), audit)
    print(n, k, len(table), 'orders', trials, 'searches', different,
          'wrong bases', nonempty, 'nonempty exception sets')


if __name__ == '__main__':
    rng = Random(35158)
    for cols in ([1,2,4,3,5,7], [1,2,3,4,8,12], [1,1,2,2,3,0], None):
        n = len(cols) if cols else 8
        rank = (lambda s: len(greedy(cols, (), s))) if cols else vamos
        for k in (1, 2, 3):
            experiment(n, rank, k, rng)
