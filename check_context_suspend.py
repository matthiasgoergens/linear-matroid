"""Exhaustive orders for small systems. Scans stand in for shared minima."""
from itertools import combinations, permutations
from check_batch_repair import scan, vamos
from check_circuit_birth import binary


def check(rank, n, edges):
    E = frozenset(range(n))
    sets = [frozenset(s) for k in range(n+1) for s in combinations(E, k)]
    D = [{y for y,z in edges if z == x} for x in E]
    orders = [o for o in permutations(E)
              if all(o.index(x) < o.index(y) for x,y in edges)]
    answers = [scan(rank, set(), o) for o in orders]
    price = {s: max(len(s & g) for g in answers) for s in sets}
    rows = [E-f for f in sets if f != E and
            all(rank(f | {x}) > rank(f) for x in E-f)]
    for H in sets:
        skipped = frozenset(y for y in E
                            if rank(H | D[y] | {y}) == rank(H | D[y]))
        assert H <= skipped and price[skipped] <= rank(H)

    # Smaller penalties exercise nontrivial optima on tiny instances.
    for c in (2, 3, 97):
        S = max(sets, key=lambda s: len(s)-c*price[s])
        assert all(len(u-S) <= c*price[u] for u in sets)
        for order, G in zip(orders, answers):
            targets = set()
            for row in rows:
                earlier = frozenset()
                for x in sorted(row, key=order.index):
                    if price[earlier] <= 1:
                        targets.add(x)
                    earlier |= {x}
            H = set(S)
            for _ in range(min(n, c+1)):
                W = {min(row-H, key=order.index) for row in rows if row-H}
                assert W <= scan(rank, set(), [x for x in order if x not in H])
                assert len(W-G) <= len(G & H) <= price[S] + len(H-S)
                H.update(W)
                if not W:
                    break
            assert targets <= H
    return len(orders)


def fan(m):
    # e0, e_i, then a second basis e0, e_i + e0.
    cols = [1 << i for i in range(m+1)]
    rank = binary(cols + [1] + [x+1 for x in cols[1:]])
    Y = set(range(m+2, 2*m+2))
    assert rank(Y) == m
    for i in range(1, m+1):
        assert rank({0,i,m+1+i}) == rank({0,i})
    # With only e_i < y_i in the transcript, any one y_i can win.
    for i in range(1, m+1):
        j = m+1+i
        assert j in scan(rank, set(), [i,j])


if __name__ == '__main__':
    total = 0
    for a in range(8):
        for b in range(8):
            for edges in ([], [(0,3),(1,4)]):
                total += check(binary([1,2,4,a,b]), 5, edges)
    total += check(vamos, 8, [(0,1),(2,3),(4,5),(6,7)])
    fan(100)
    print(total, 'order/transcript cases passed, plus rank-100 fan.')
