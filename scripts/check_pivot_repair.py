"""Exhaust covers, attainable predictions and residual ideals on tiny packets."""
from collections import Counter
from itertools import combinations, permutations
from random import Random

from check_packet_splice import greedy


def trial(rng, n):
    # Packets are indexed in true order. Element IDs fix the order inside each.
    keys = frozenset(range(n))
    packet = [y for y in range(n) for _ in range(rng.randint(1, 3))]
    E = set(range(len(packet)))
    dim = rng.randint(1, len(E))
    cols = [rng.randrange(1 << dim) for _ in packet]

    def closure(arcs):
        out = set(arcs)
        for y in keys:
            out |= {(x, z) for x, a in out if a == y for b, z in out if b == y}
        return out

    P = closure((x, y) for x, y in combinations(range(n), 2) if rng.random() < .2)
    Q = closure(P | {(x, y) for x, y in combinations(range(n), 2) if rng.random() < .4})
    B = frozenset(greedy(cols, range(len(E))))
    candidates = {}
    learned = set()
    for order in permutations(range(n)):
        if any(order.index(x) > order.index(y) for x, y in P):
            continue
        scan = sorted(range(len(E)), key=lambda x: order.index(packet[x]))
        W0 = frozenset(greedy(cols, scan))
        if all(order.index(x) < order.index(y) for x, y in Q):
            learned.add(W0)
        if W0 in candidates:
            continue
        exchange = {(packet[x], packet[z]) for x in W0 for z in E-W0
                    if packet[x] != packet[z] and len(greedy(cols, W0-{x} | {z})) == len(W0)}
        candidates[W0] = closure(P | exchange)-Q

    subsets = [frozenset(y for y in keys if mask >> y & 1) for mask in range(1 << n)]
    elems = {I: {x for x in E if packet[x] in I} for I in subsets}
    ranks = {I: len(greedy(cols, elems[I | {x for x, y in P if y in I}])) for I in subsets}
    stats = Counter(instances=1)
    for C in subsets:
        W = keys-C

        def covered(A):
            return all(x in C or y in C for x, y in candidates[A])

        stats['no_true_cover'] += not covered(B)
        stats['covers'] += 1
        ideals = [I for I in subsets if I <= W and
                  all(x in I for x, y in Q if x in W and y in I)]
        # Map each packet to the earliest selected successor in the
        # augmented order. Group in original ID order within each owner.
        L = closure(P | {(x, y) for x, y in Q if x in W and y in W})
        plans = []
        for A in subsets:
            if not A <= W:
                continue
            owner = {x: min((y for y in A if x == y or (x, y) in L), default=n)
                     for x in keys}
            assert all(owner[x] <= owner[y] for x, y in L)
            scan = sorted((x for x in range(len(packet)) if owner[packet[x]] < n),
                          key=lambda x: owner[packet[x]])
            chosen = greedy(cols, scan)
            I = frozenset()
            for y in sorted(A):
                J = I | {y} | {x for x, z in Q if z == y and x in W}
                gain = sum(owner[packet[x]] == y for x in chosen)
                plans.append((I, J, gain, {x for x in W if owner[x] == y}))
                I = J
        seen = {}
        for B0 in candidates:
            if not covered(B0):
                continue
            counts = tuple(sum(packet[x] == y for x in B0) for y in sorted(C))
            assert counts not in seen, (cols, packet, P, Q, C, seen.get(counts), B0)
            seen[counts] = B0
            h = {I: ranks[I]-len(B0 & elems[I]) for I in ideals}
            assert h[W] <= len(elems[C])
            for I, J, gain, owners in plans:
                assert h[J]-h[I] == gain-len(elems[frozenset(owners)] & B0)
                stats['owner_steps'] += 1
            for I in ideals:
                for y in W-I:
                    J = I | {y}
                    if J in h:
                        assert h[I] <= h[J]
                        stats['ideal_steps'] += 1
            I = frozenset()
            for y in sorted(W):
                J = I | {y}
                if h[J] == h[I]:
                    assert not (B-B0) & elems[frozenset({y})]
                    stats['zero_steps'] += 1
                I = J
            stats['predictions'] += 1
            stats['alternate'] += B0 != B
            stats['infeasible_for_Q'] += B0 not in learned
    return stats


if __name__ == '__main__':
    rng = Random(20261230)
    total = Counter()
    for size in range(2, 7):
        for _ in range(60):
            total.update(trial(rng, size))
    print(dict(total))
