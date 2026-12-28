"""Exhaust 3 by 3 active graphs in several prescribed edge orders.

Use explicit active edges in place of the batched comparison primitive.
Each vertex is one bit. Each edge is the union of its two endpoints.
"""
from itertools import combinations
from math import comb

ROWS, KEYS, ALL = 7, 56, 63
VERTICES = tuple(1 << i for i in range(6))
EDGES = tuple(r | k for r in VERTICES[:3] for k in VERTICES[3:])
ORDERS = (range(9), (0, 4, 8, 3, 7, 2, 6, 1, 5), (1, 4, 0, 7, 3, 8, 2, 5, 6))


def scan(edges, live):
    result = []
    for e in edges:
        if live & e == e:
            result.append(e)
            live ^= e
    return result


def maximum(edges):
    for h in range(3, 0, -1):
        for chosen in combinations(edges, h):
            used = 0
            for edge in chosen:
                used |= edge
            if used.bit_count() == 2 * h:
                return h
    return 0


def check(edges):
    scans = [scan(edges, v) for v in range(64)]
    matched = [sum(p) for p in scans]  # Accepted edges are disjoint.
    truth = scans[ALL]
    for v, pilot in enumerate(scans):
        free = v ^ matched[v]
        for x in VERTICES:
            if x & v:
                continue
            # One-vertex steps imply dominance for arbitrary inclusions.
            same = ROWS if x & ROWS else KEYS
            other = ALL ^ same
            after = (v | x) ^ matched[v | x]
            assert not (free & same & ~after)
            assert not (after & other & ~free)
            assert len(pilot) <= len(scans[v | x])

        if all(e & v for e in edges):
            outside_rows = matched[v ^ ROWS] & ROWS
            outside_keys = matched[v ^ KEYS] & KEYS
            core = v | outside_rows | outside_keys
            assert core.bit_count() <= 2 * v.bit_count()
            assert scans[core] == truth

    for applicants in (ROWS, KEYS):
        for slots in range(64):
            if slots & applicants:
                continue
            survivors = winners = 0
            for v, pilot in enumerate(scans):
                if v & ~applicants != slots:
                    continue
                keep = matched[v] & applicants
                winners += len(pilot)
                # Test absent applicants together using only pilot slot times.
                available = slots
                for e in edges:
                    if e & available and not (e & applicants & v):
                        keep |= e & applicants
                    if e in pilot:
                        available &= ~e
                for x in VERTICES:
                    if x & applicants:
                        assert keep & x == matched[v | x] & x
                assert scans[slots | keep] == scans[slots | applicants]
                survivors += keep.bit_count()
            assert survivors == 2 * winners <= 2 * 8 * slots.bit_count()

    ranks = [maximum(edges[:i]) for i in range(len(edges) + 1)]
    for t in (1, 2, 3):
        costs = []
        for v, pilot in enumerate(scans):
            end = edges.index(pilot[t - 1]) + 1 if len(pilot) >= t else len(edges)
            assert scan(edges[:end], ALL)[:t] == truth[:t]
            costs.append(ranks[end])
        assert sum(costs) <= 64 * 4 * (2 * t + 1)
        for h in range(1, ranks[-1] + 1):
            # Compare the entire cutoff tail with Bin(h, 1/4).
            num = sum(comb(h, i) * 3 ** (h - i) for i in range(min(h, 2 * t) + 1))
            assert sum(c >= h for c in costs) * 4**h <= 64 * num


if __name__ == '__main__':
    for order in ORDERS:
        for graph in range(512):
            check([EDGES[i] for i in order if graph >> i & 1])
    print(f'Checked 512 active graphs in {len(ORDERS)} priority orders, all covers and samples.')
