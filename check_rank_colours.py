"""Check both rank bounds with unrelated quota trees and binary matroids."""
from itertools import product
from random import Random

from check_boundary import greedy
from check_laminar_screen import hierarchy


def check(cols, order, caps):
    def rank(labels):
        return len(greedy(cols, (), labels))

    H = set()
    for x in order:
        if all(len(H & a) < k for a, k in caps.items() if x in a):
            H.add(x)
    G = greedy(cols, (), order)
    groups = {}
    for x in order:
        if x not in H:
            node = min((a for a, k in caps.items() if x in a and len(a & H) == k),
                       key=len)
            assert all(order.index(y) < order.index(x) for y in node & H)
            groups.setdefault(node, set()).add(x)
    h = max(1, max(sum(x in node for node in groups) for x in H) if H else 0)
    f = len(H) - rank(H)
    e = 0
    # Each rate is num/den. Clear denominators before checking the expectation.
    rates = [(1, 2*h), (1, 3), (3, 4)]
    totals = [0] * len(rates)
    for bits in product((0, 1), repeat=len(groups)):
        nodes = [a for a, chosen in zip(groups, bits) if chosen]
        union = set().union(*nodes)
        C = H & union
        X = set().union(*(groups[a] for a in nodes))
        u = rank(C | X) - len(C)
        a = len(H) - rank(H | X)
        e = max(e, rank(union) - len(C))
        for i, (num, den) in enumerate(rates):
            weight = num**sum(bits) * (den-num)**(len(bits)-sum(bits))
            totals[i] += weight * (den**h * u + (den**h - (den-num)**h) * a)
    for total, (num, den) in zip(totals, rates):
        assert num * (den-num)**h * len(G-H) * den**len(groups) <= total * den
    assert len(G-H) <= h * (4*e + 2*f)
    # Opening order is insertion order within each depth.
    for depth in {sum(a <= b for b in caps) for a in groups}:
        U, V, W = set(), set(), set()
        bill = 0
        targets = set()
        for node, B in groups.items():
            if sum(node <= b for b in caps) != depth:
                continue
            A = H & node
            bill += rank(U | V | A | B) - rank(U | V | A)
            if rank(U | A) - rank(U) < rank(V | A) - rank(V):
                U, V = V, U
            U |= A | B
            W |= A
            targets |= B
            assert bill + rank(U | W) + rank(V | W) <= 2 * (rank(U) + rank(V))
        assert len(G & targets) <= bill <= 4*e + 2*f
    return int(f > 0), int(len(G) != len(H)), int(h > 1)


if __name__ == '__main__':
    rng = Random(395)
    counts = [0, 0, 0]
    for _ in range(5000):
        n = rng.randint(2, 17)
        order = list(range(n))
        caps = {a: rng.randint(0, len(a)) for a in hierarchy(rng, order)}
        rng.shuffle(order)
        size = 1 << rng.randint(1, n)
        for i, value in enumerate(check([rng.randrange(size) for _ in order], order, caps)):
            counts[i] += value
    print('5000 instances. Dependent, unequal rank, overlapping sources:', counts)
