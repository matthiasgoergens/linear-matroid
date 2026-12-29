"""Promotion paths for binary matroids with two perfect surviving matchings.

Labels 0..n-1 are x, n..2n-1 are y. F rows index x, D rows index y.
The two representations in this common order are [I | F] and [D | I].
"""
from collections import Counter
from itertools import permutations
from random import Random

from check_pivot_cube import scan


def positions(order):
    return [order.index(i) for i in range(len(order))]


def cover(vertices, edges):
    """Bipartite matching from the supplied tails to their reachable heads."""
    mate = {}

    def augment(v, seen):
        for w in edges[v]:
            if w in seen:
                continue
            seen.add(w)
            if w not in mate or augment(mate[w], seen):
                mate[w] = v
                return True
        return False

    return sum(augment(v, set()) for v in vertices)


def check(sig, P, Q, F, D, counts):
    n = len(sig)
    indices = range(n)
    p, q = positions(P), positions(Q)
    units = [1 << i for i in indices]
    for i in indices:
        assert F[i] & units[i] and D[i] & units[sig[i]]
        for j in indices:
            if F[j] & units[i]:
                assert p[j] < p[n+i] and (q[n+i] < q[j]) == (j == i)
            if D[i] & units[j]:
                assert q[n+i] < q[j] and (p[j] < p[n+i]) == (j == sig[i])

    def columns(rows):
        return [sum(units[i] for i in indices if rows[i] & units[j]) for j in indices]

    A = units + columns(F)
    B = columns(D) + units
    w = len(scan([a | (b << n) for a, b in zip(A, B)], P)) - n
    counts['instances'] += 1
    for mask in range(1 << n):
        S = {i for i in indices if mask & units[i]}
        if not S.isdisjoint(map(sig.__getitem__, S)):
            continue
        T = sorted(P, key=lambda z: z-n not in S)
        a, b = scan(A, T), scan(B, T)
        assert b == (set(indices) - {sig[i] for i in S}) | {n+i for i in S}
        assert {n+i for i in S} <= a
        d = len(b-a)
        assert d <= w
        # Track all actual x_{sig(i)} losses and match into x_i wins on S.
        heads = S & a
        tails = {i for i in S if sig[i] not in a}
        edges = {}
        for ell in S:
            j = sig[ell]
            reached = {i for i in S if F[j] & units[i]}
            todo = list(reached)
            while todo:
                v = todo.pop()
                for i in S - reached:
                    if F[v] & units[i]:
                        reached.add(i)
                        todo.append(i)
            edges[ell] = {i for i in reached if p[i] < p[j]}
            assert all(q[n+ell] < q[j] < q[n+i] for i in edges[ell])
        restricted = {i: edges[i] & heads for i in tails}
        assert cover(tails, restricted) == len(tails)
        direct = {i: {j for j in restricted[i] if F[sig[i]] & units[j]} for i in tails}
        counts['needs_detour'] += cover(tails, direct) < len(tails)
        assert cover(S, edges) >= len(tails) == len(S) - d
        # At each threshold simultaneously link all earlier tails to
        # earlier winning heads. Non-endpoints must continue or use
        # their diagonal, so Hall on these left vertices tests linkage.
        for t in tails:
            cut = p[sig[t]]
            starts = {sig[z] for z in tails if p[sig[z]] <= cut}
            ends = {i for i in heads if p[i] < cut}
            left = starts | (S - ends)
            nbr = {j: {i for i in S if F[j] & units[i]} for j in left}
            assert cover(left, nbr) == len(left)
            counts['linkages'] += 1
        counts['sets'] += 1
        counts['positive_stacked_bound'] += len(S) > w
        counts['positive_promotion_bound'] += len(S) > d
        counts['actual_tail_count'] += len(tails)


def examples(sig, P, Q, rng=None):
    n = len(sig)
    p, q = positions(P), positions(Q)
    F = [1 << i for i in range(n)]
    D = [1 << i for i in sig]
    choices = []
    for i in range(n):
        for j in range(n):
            if p[j] < p[n+i] and q[j] < q[n+i]:
                choices.append((0, j, i))
            if p[n+i] < p[j] and q[n+i] < q[j]:
                choices.append((1, i, j))
    masks = range(1 << len(choices))
    if rng is not None:
        masks = [rng.getrandbits(len(choices))]
    for mask in masks:
        rows = [F.copy(), D.copy()]
        for h, (side, i, j) in enumerate(choices):
            if mask >> h & 1:
                rows[side][i] |= 1 << j
        yield rows


def random_order(n, deps, rng):
    order = []
    remaining = set(range(2*n))
    while remaining:
        z = rng.choice([i for i in sorted(remaining) if remaining.isdisjoint(deps.get(i, ()))])
        order.append(z)
        remaining.remove(z)
    return order


def main():
    counts = Counter()
    # All presentations through n=3 modulo simultaneous index relabelling
    # that places the y labels in ascending order under Q.
    for n in range(1, 4):
        ids = range(n)
        orders = [positions(o) for o in permutations(range(2*n))]
        for sig in permutations(ids):
            ps = [p for p in orders if all(max(p[i], p[sig[i]]) < p[n+i] for i in ids)]
            qs = [q for q in orders if q[n:] == sorted(q[n:]) and
                  all(q[n+i] < min(q[i], q[sig[i]]) for i in ids)]
            for p in ps:
                for q in qs:
                    P, Q = positions(p), positions(q)
                    for F, D in examples(sig, P, Q):
                        check(sig, P, Q, F, D, counts)
    print('exhaustive', dict(counts))
    counts.clear()
    rng = Random(20261229)
    for n in range(4, 10):
        for _ in range(200):
            sig = rng.sample(range(n), n)
            P = random_order(n, {n+i: {i, sig[i]} for i in range(n)}, rng)
            Q = random_order(n, {i: {n+i, n+sig.index(i)} for i in range(n)}, rng)
            for F, D in examples(sig, P, Q, rng):
                check(sig, P, Q, F, D, counts)
    print('seeded', dict(counts))
    counts.clear()
    # A binary witness with stacked excess 3 and independent sets of size 4.
    check([1,0,3,2,5,4,7,6],
          [0,1,2,3,10,11,4,5,12,13,6,7,8,9,14,15],
          [12,13,14,15,6,7,8,9,0,1,10,11,2,3,4,5],
          [13,14,4,8,16,32,67,131], [2,1,56,52,224,208,128,64], counts)
    assert counts['positive_stacked_bound'] == 16
    print('witness', dict(counts))
    counts.clear()
    # For S={1,2,3}, x0 must reach x2 through index 1.
    check([3,4,5,0,1,2],
          [2,0,1,3,4,5,6,7,8,9,10,11],
          [6,9,0,7,10,1,8,11,2,3,4,5],
          [3,6,4,8,16,32], [8,16,32,1,2,4], counts)
    assert counts['needs_detour']
    print('detour', dict(counts))


if __name__ == '__main__':
    main()
