#!/usr/bin/env python3
"""Independent check of one level of the tree code in Codex's FUTURE_TREES.

Written from the note alone.  For a random binary matroid and a random
order, form the hidden split with a small cap (insert outsiders cheapest
first into the exchange graph of the optimum, close a component when it
exceeds the cap).  Then, as the note allows, forget the optimum and lift
ARBITRARY bases of the slices (trigger deleted) to a basis B of the whole
matroid.  Check that

  1. B is a basis, the trigger deletion preserves the slice rank, and
     after deleting the trigger the slice components have size <= cap,
  2. every exchange at B goes weakly forward in block order, there is
     none between different final components, and the graph induced on
     each block is connected,
  3. taking a spanning tree in each block and final component and
     keeping only the degrees, EVERY acyclic edge set of the graph of B
     with those degrees has exactly the blocks and final components as
     its connected components.

Usage: check_future_trees_independent.py [n] [samples] [seed] [cap]
"""
import os
import random
import sys


def reduce(v, ech):
    for b in ech:
        v = min(v, v ^ b)
    return v


def rank(vecs):
    ech = []
    for v in vecs:
        v = reduce(v, ech)
        if v:
            ech.append(v)
            ech.sort(reverse=True)
    return len(ech)


def components(vertices, edges):
    parent = {v: v for v in vertices}

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for x, y in edges:
        if x in parent and y in parent:
            parent[find(x)] = find(y)
    out = {}
    for v in vertices:
        out.setdefault(find(v), set()).add(v)
    return sorted((frozenset(c) for c in out.values()), key=min)


def graph_of(vec, basis, labels):
    """Exchange edges (winner, outsider) at a basis."""
    edges = []
    full = len(basis)
    for y in labels:
        if y in basis:
            continue
        for x in basis:
            if rank([vec[b] for b in basis if b != x] + [vec[y]]) == full:
                edges.append((x, y))
    return edges


def random_basis(vec, contracted, labels, rng):
    base = [vec[c] for c in contracted]
    r0 = rank(base)
    chosen = []
    order = list(labels)
    rng.shuffle(order)
    for x in order:
        if rank(base + [vec[c] for c in chosen] + [vec[x]]) > r0 + len(chosen):
            chosen.append(x)
    return chosen


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    samples = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    cap = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    done = closed_total = realisations = several = 0
    while done < samples:
        R = rng.randrange(2, n - 1)
        if os.environ.get("SPARSE"):
            # columns with two or three ones: long thin exchange graphs
            vec = [1 << i for i in range(R)]
            for _ in range(n - R):
                picks = rng.sample(range(R), min(R, rng.choice((2, 2, 3))))
                vec.append(sum(1 << i for i in picks))
        else:
            vec = [1 << i for i in range(R)] + [rng.randrange(1, 1 << R) for _ in range(n - R)]
        rng.shuffle(vec)
        labels = list(range(n))
        G = []
        for x in labels:
            if rank([vec[g] for g in G] + [vec[x]]) > len(G):
                G.append(x)
        edges_g = graph_of(vec, G, labels)
        # hidden split
        remaining = set(G)
        blocks, triggers = [], []
        for y in labels:
            if y in G:
                continue
            remaining.add(y)
            live = [(a, b) for a, b in edges_g if a in remaining and b in remaining]
            comp = next(c for c in components(remaining, live) if y in c)
            if len(comp) > cap:
                blocks.append(comp)
                triggers.append(y)
                remaining -= comp
        if not blocks:
            continue
        done += 1
        closed_total += len(blocks)
        # arbitrary lifted basis
        B = []
        before = []
        for block, t in zip(blocks, triggers):
            base = [vec[c] for c in before]
            slice_rank = rank(base + [vec[x] for x in block]) - rank(base)
            part = random_basis(vec, before, sorted(block - {t}), rng)
            assert len(part) == slice_rank, "trigger deletion changed the rank"
            B += part
            before += sorted(block)
        final = sorted(remaining)
        B += random_basis(vec, before, final, rng)
        assert len(B) == R and rank([vec[b] for b in B]) == R, "lift is not a basis"
        edges = graph_of(vec, B, labels)
        where = {}
        for i, block in enumerate(blocks):
            for x in block:
                where[x] = i
        for x in final:
            where[x] = len(blocks)
        assert all(where[x] <= where[y] for x, y in edges), "backward exchange"
        parts = list(blocks)
        for block, t in zip(blocks, triggers):
            inside = [e for e in edges if e[0] in block and e[1] in block]
            assert len(components(block, inside)) == 1, "block graph disconnected"
            rest = block - {t}
            assert all(len(c) <= cap for c in components(rest, inside)), "large component"
        inside = [e for e in edges if where[e[0]] == len(blocks) and where[e[1]] == len(blocks)]
        finals = components(final, inside)
        assert all(len(c) <= cap for c in finals)
        parts += finals
        # spanning trees and degrees
        forest = []
        for part in parts:
            seen = {rng.choice(sorted(part))}
            grew = True
            while grew:
                grew = False
                for x, y in rng.sample(edges, len(edges)):
                    if x in part and y in part and (x in seen) != (y in seen):
                        forest.append((x, y))
                        seen |= {x, y}
                        grew = True
            assert seen == set(part)
        degree = [0] * n
        for x, y in forest:
            degree[x] += 1
            degree[y] += 1
        want = sorted(parts, key=min)
        count = 0
        found = []
        need = list(degree)
        # edges still to come at each label, for pruning
        later = [[0] * n for _ in range(len(edges) + 1)]
        for k in range(len(edges) - 1, -1, -1):
            later[k] = list(later[k + 1])
            later[k][edges[k][0]] += 1
            later[k][edges[k][1]] += 1

        def search(k, chosen):
            if len(found) > 20000:
                return
            if any(need[v] > later[k][v] for v in labels):
                return
            if k == len(edges):
                found.append(tuple(chosen))
                return
            x, y = edges[k]
            if need[x] and need[y]:
                need[x] -= 1
                need[y] -= 1
                chosen.append((x, y))
                search(k + 1, chosen)
                chosen.pop()
                need[x] += 1
                need[y] += 1
            search(k + 1, chosen)

        search(0, [])
        for subset in found:
            comps = components(labels, subset)
            if len(comps) != n - len(subset):
                continue        # contains a cycle
            count += 1
            assert comps == want, "a realisation gives different parts"
        assert count >= 1
        realisations += count
        several += count > 1
    print("n=%d cap=%d: %d instances, %d closed blocks, %d acyclic realisations, "
          "%d instances with more than one, all recover the parts"
          % (n, cap, done, closed_total, realisations, several))


if __name__ == "__main__":
    main()
