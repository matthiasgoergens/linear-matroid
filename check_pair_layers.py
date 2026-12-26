"""Brute-force checks for the pairing statements of CYCLIC_FLATS.md.

(U) Unique pairing: if a matroid on 2r labels has chains of flats
    F_1 < ... < F_r with |F_i| = 2i and rank(F_i) = i ("complete pair flags"),
    then all of them induce the same partition into pairs F_i - F_{i-1}.
(T) For every order, the set of adjacent mutual exchange pairs (winner at
    position q, loser at q+1, each the other's critical partner) is determined
    by (greedy basis, set of matched labels); hence at most 4^m such matchings.

Usage: uv run python pairing.py
"""
import itertools
import random

from check_cyclic_flats import (Matroid, binary, direct_sum_uniform, graphic, nested,
                   poset_staircase, popcount, staircase)


def pair_flags(M):
    """all pairings induced by complete pair flags, by DFS over flats."""
    m, r = M.m, M.r
    if m % 2:
        return set()
    found = set()

    def is_flat(A):
        return all((A >> e) & 1 or r[A | (1 << e)] > r[A] for e in range(m))

    def rec(F, i, pairs):
        if F == M.full:
            found.add(frozenset(pairs))
            return
        rest = [e for e in range(m) if not (F >> e) & 1]
        for a, b in itertools.combinations(rest, 2):
            F2 = F | (1 << a) | (1 << b)
            if r[F2] == i + 1 and is_flat(F2):
                rec(F2, i + 1, pairs + [(a, b)])

    if r[0] == 0 and is_flat(0):
        rec(0, 0, [])
    return found


def adjacent_matching(M, order):
    pos, partner = M.greedy_partners(order)
    G = 0
    prefix = 0
    for e in order:
        if M.r[prefix | (1 << e)] > M.r[prefix]:
            G |= 1 << e
        prefix |= 1 << e
    pairs = []
    for q in range(len(order) - 1):
        a, b = order[q], order[q + 1]
        if (G >> a) & 1 and not (G >> b) & 1 and partner[b] == pos[a] and partner[a] == pos[b]:
            pairs.append((min(a, b), max(a, b)))
    return G, frozenset(pairs)


def main():
    rnd = random.Random(11)
    fams = [staircase(4), direct_sum_uniform([(1, 2)] * 4),
            poset_staircase(4, {(0, 2), (1, 2), (0, 3), (1, 3)}, "S_P(2+2 complete)"),
            poset_staircase(4, {(0, 1), (0, 2), (0, 3), (1, 3), (2, 3)}, "S_P(diamond)"),
            poset_staircase(4, {(0, 2), (1, 3)}, "S_P(two chains)"),
            graphic(4, [(0, 1), (0, 1), (0, 2), (1, 2), (0, 3), (2, 3), (1, 3), (1, 3)], "fan8"),
            graphic(5, [(0, 1), (0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (3, 4)], "2tree8"),
            nested([4, 4], [2, 4])]
    for t in range(40):
        cols = [rnd.randrange(1, 16) for _ in range(8)]
        fams.append(binary(cols, "randbin8_%d" % t))
    with_flags = 0
    for M in fams:
        P = pair_flags(M)
        assert len(P) <= 1, (M.name, P)
        with_flags += len(P)
        seen = {}
        matchings = set()
        for order in itertools.permutations(range(M.m)):
            G, mt = adjacent_matching(M, list(order))
            V = 0
            for a, b in mt:
                V |= (1 << a) | (1 << b)
            # every sub-matching is also governed by (G, its vertex set); check the
            # full one and all sub-matchings obtained by dropping one pair
            subs = [mt] + [mt - {p} for p in mt]
            for sm in subs:
                Vs = 0
                for a, b in sm:
                    Vs |= (1 << a) | (1 << b)
                key = (G, Vs)
                if key in seen:
                    assert seen[key] == sm, (M.name, key, seen[key], sm)
                else:
                    seen[key] = sm
            matchings.add(mt)
        big = max(len(x) for x in matchings)
        print("%-20s m=%d rank=%d  pairings from complete pair flags: %d   distinct maximal adjacent matchings over all orders: %d (largest has %d pairs)  4^m=%d"
              % (M.name, M.m, M.r[M.full], len(P), len(matchings), big, 4 ** M.m))
    print("matroids with a complete pair flag:", with_flags)


if __name__ == "__main__":
    main()
