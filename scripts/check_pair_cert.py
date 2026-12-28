"""Check rank-six encoding of graphs by two-comparison loss certificates.

Label i is represented by dummy 2*i below real 2*i+1.  The only initially
known comparisons are these disjoint pairs.  At least four labels ensure
the ground set has rank six even when a six-set is a nonbasis.
"""
from itertools import combinations
from random import Random


def real(i):
    return 2*i + 1


def ranks(n, triples):
    assert n >= 4
    holes = {sum(3 << (2*i) for i in triple) for triple in triples}
    return [min(6, s.bit_count()) - int(s in holes) for s in range(1 << (2*n))]


def check_rank(r, n):
    assert r[0] == 0 and r[-1] == 6
    bits = [1 << i for i in range(2*n)]
    for s, base in enumerate(r):
        outside = [i for i in bits if not i & s]
        assert all(base <= r[s | i] <= base + 1 for i in outside)
        # Single-element diminishing returns implies the general inequality.
        for i, j in combinations(outside, 2):
            assert r[s | i] + r[s | j] >= base + r[s | i | j]


def sample_order(n, rng):
    # The first occurrence of each label is its dummy.
    labels = list(range(n))*2
    rng.shuffle(labels)
    seen = set()
    order = []
    for i in labels:
        order.append(2*i + int(i in seen))
        seen.add(i)
    return order


def check_order(r, triples, targets, order):
    pos = {v: i for i, v in enumerate(order)}
    want = {t for t, a, b in triples if max(pos[real(a)], pos[real(b)]) < pos[real(t)]}
    queries = [(a, b) for a, b in combinations(order, 2) if a//2 != b//2]
    found = set()
    indirect = set()
    for size in range(3):
        for extra in combinations(queries, size):
            pred = [1 << (i-1) if i % 2 else 0 for i in range(len(order))]
            for u, v in extra:
                pred[v] |= 1 << u
            # Propagate predecessors in topological order. A target must
            # lose iff it loses when placed immediately after its ancestors.
            for v in order:
                incoming = pred[v]
                while incoming:
                    bit = incoming & -incoming
                    pred[v] |= pred[bit.bit_length()-1]
                    incoming ^= bit
            for t in targets:
                x = real(t)
                s = pred[x]
                if r[s] == r[s | (1 << x)]:
                    assert size == 2
                    found.add(t)
                    if any(x not in pair for pair in extra):
                        indirect.add(t)
    assert found == want, (order, triples, found, want)
    return len(found), len(indirect)


def main():
    rng = Random(713)
    instances = orders = positives = indirect = 0
    for n, count in [(4, 8), (5, 12), (6, 8), (7, 2)]:
        targets = range(1 if n == 4 else 2)
        keys = range(len(targets), n)
        choices = [(t, a, b) for t in targets for a, b in combinations(keys, 2)]
        for j in range(count):
            # Exhaust the graphs on three keys, then use random graph families.
            mask = j if n == 4 else rng.getrandbits(len(choices))
            triples = [c for i, c in enumerate(choices) if mask >> i & 1]
            r = ranks(n, triples)
            check_rank(r, n)
            instances += 1
            for _ in range(6):
                yes, other = check_order(r, triples, targets, sample_order(n, rng))
                positives += yes
                indirect += other
                orders += 1
    assert positives and indirect
    print(f"{instances} matroids, {orders} orders, {positives} certified target losses, "
          f"{indirect} with a nonincident comparison")


if __name__ == '__main__':
    main()
