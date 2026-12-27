#!/usr/bin/env python3
"""A candidate hard family: projected cubic graphs.

Take the cycle matroid of a random cubic graph on V vertices (edges as
incidence vectors in GF(2)^V) and pass to the quotient by a random subspace
A of K even-weight vectors.  Circuits of the quotient are the edge sets
whose boundary lies in A: the cycles of the graph survive, the new ones are
long.  Cocircuits are the cuts d(X) with X orthogonal to A, so the vertex
stars (the small cocircuits that make graphs easy for Boruvka) are gone
once K is a few times log V.

Orders tried: random, and a greedy "interleaved" tight order that keeps
picking a parallel class of the current contraction of size two when there
is one, and otherwise the single label that creates the most such classes
(among a few candidates).

Reports comparisons per label for pivot quicksort (or the hybrid when
HYBRID=1) and for circuit rounds, and the girth/cogirth actually seen.

Usage: explore_projected_graph.py [V ...]     (env K, HYBRID, TRIES)
"""
import os
import random
import sys

from explore_cell_peel import solve
from explore_circuit_rounds import round_sets, run
from explore_sample_basis import greedy


def reduce(v, piv):
    while v:
        h = v.bit_length() - 1
        if h not in piv:
            return v
        v ^= piv[h]
    return 0


def cubic(V, rng):
    while True:
        stubs = [v for v in range(V) for _ in range(3)]
        rng.shuffle(stubs)
        edges = set()
        ok = True
        for i in range(0, len(stubs), 2):
            a, b = stubs[i], stubs[i + 1]
            if a == b or (min(a, b), max(a, b)) in edges:
                ok = False
                break
            edges.add((min(a, b), max(a, b)))
        if ok:
            return sorted(edges)


def build(V, K, rng):
    edges = cubic(V, rng)
    piv = {}
    while len(piv) < K:
        a = rng.getrandbits(V)
        if bin(a).count("1") % 2:
            a ^= 1
        a = reduce(a, piv)
        if a:
            piv[a.bit_length() - 1] = a
    vecs = {}
    for i, (a, b) in enumerate(edges):
        v = reduce(1 << a | 1 << b, piv)
        assert v
        vecs[i] = v
    return vecs


def interleaved(vecs, rng, look=6):
    cur = dict(vecs)
    order = []

    def classes(d):
        cl = {}
        for e, v in d.items():
            cl.setdefault(v, []).append(e)
        return cl

    def contract(d, v):
        h = v.bit_length() - 1
        out = {}
        for e, u in d.items():
            if u >> h & 1:
                u ^= v
            if u:
                out[e] = u
        return out

    sizes = []
    while cur:
        cl = classes(cur)
        small = [c for c in cl.values() if len(c) >= 2]
        if small:
            c = min(small, key=len)
        else:
            cands = rng.sample(sorted(cur), min(look, len(cur)))
            best = None
            for x in cands:
                nxt = contract(cur, cur[x])
                score = sum(1 for c in classes(nxt).values() if len(c) == 2)
                if best is None or score > best[0]:
                    best = (score, x)
            c = [best[1]]
        rng.shuffle(c)
        order += c
        sizes.append(len(c))
        cur = contract(cur, cur[c[0]])
    return order, sizes


def main():
    Vs = [int(a) for a in sys.argv[1:]] or [80, 340]
    for V in Vs:
        K = int(os.environ.get("K", "0")) or 3 * V.bit_length()
        rng = random.Random(V)
        vecs = build(V, K, rng)
        n = len(vecs)
        circs, cocircs = round_sets(vecs, random.Random(5))
        lc = sorted(len(s) for s in circs.values())
        ld = sorted(len(s) for s in cocircs.values())
        print("V = %d, K = %d, n = %d; shortest circuits found: min %d median %d; cocircuits: min %d median %d"
              % (V, K, n, lc[0], lc[len(lc) // 2], ld[0], ld[len(ld) // 2]))
        rand = list(vecs)
        rng.shuffle(rand)
        inter, sizes = interleaved(vecs, rng)
        hist = {}
        for s in sizes:
            hist[min(s, 4)] = hist.get(min(s, 4), 0) + 1
        print("  interleaved order block sizes (4 = four or more):", sorted(hist.items()),
              "largest", max(sizes))
        for name, order in (("random order", rand), ("interleaved tight order", inter)):
            rank = {e: i for i, e in enumerate(order)}
            want = set(greedy(vecs, rank))
            stats = {"pivot": 0, "parallel": 0, "circuit": 0}
            winners = set()
            r2 = random.Random(9)
            sh = list(vecs.items())
            r2.shuffle(sh)
            solve(dict(sh), rank, r2, stats, winners)
            assert winners == want
            w2, rounds, charge = run(vecs, rank, random.Random(4))
            assert w2 == want
            print("  %-26s rank %d  peel %.2f  circuit rounds %.2f (%d rounds) per label"
                  % (name, len(want), sum(stats.values()) / n, charge / n, rounds), flush=True)


if __name__ == "__main__":
    main()
