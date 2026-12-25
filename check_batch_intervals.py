"""Compare unoriented query obstructions with direct graph reachability."""
from itertools import combinations, permutations
from random import Random
from check_batch_graph import dag
from check_range_cube import greedy


def check(cols, graphs):
    E = range(len(cols))
    r = greedy(E, cols).bit_count()
    def basis(a):
        return greedy(sorted(a), cols).bit_count() == r
    bases = [frozenset(t) for t in combinations(E, r) if basis(t)]
    arcs = {a: {(x,y) for x in a for y in set(E)-a if basis(a-{x}|{y})} for a in bases}
    count = windows = 0
    for A in bases:
        for B in bases:
            X, W = A-B, B-A
            if not W:
                continue
            forbidden = []
            for order in permutations(X):
                pos = {x:i for i,x in enumerate(order)}
                lo, hi = pos.copy(), pos.copy()
                for w in W:
                    lo[w] = min(pos[x] for x in X if (w,x) in arcs[B])
                    hi[w] = max(pos[x] for x in X if (x,w) in arcs[A])
                forbidden.append({(x,y) for x,y in combinations(sorted(X|W),2)
                                  if lo[x] <= hi[y] and lo[y] <= hi[x]})
                # Displace one W label per incoming X.
                old = W
                for i,x in enumerate(order):
                    seq = sorted(A&B) + list(order[:i+1]) + sorted(W)
                    mask = greedy(seq, cols)
                    new = {w for w in W if mask >> w & 1}
                    assert new <= old and len(old-new) == 1
                    w, = old-new
                    assert lo[w] <= i <= hi[w]
                    old = new
                    windows += 1
            for g in graphs:
                possible = any(not g & f for f in forbidden)
                def orientations():
                    for bits in range(1 << len(g)):
                        p = {(y,x) if bits>>i&1 else (x,y)
                             for i,(x,y) in enumerate(sorted(g))}
                        joins = {(x,z) for x,y in p for j,z in arcs[B] if y == j}
                        yield dag(E,p | arcs[A] | joins)
                assert possible == any(orientations()), (A,B,g)
                count += 1
    return count, windows


if __name__ == '__main__':
    rng = Random(253)
    edges = list(combinations(range(4),2))
    all_graphs = [{e for i,e in enumerate(edges) if b>>i&1} for b in range(64)]
    trials = [check(cols, all_graphs) for cols in ([1,2,3,1],[1,2,1,2],[1,1,1,1])]
    for _ in range(40):
        cols = [rng.randrange(1,8) for _ in range(6)]
        edges = list(combinations(range(6),2))
        graphs = [set(rng.sample(edges,i)) for i in range(6)]
        trials.append(check(cols, graphs))
    print('basis pair / graph tests, matching positions:', tuple(map(sum, zip(*trials))))
