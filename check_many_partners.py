"""Audit contraction and inversion witnesses on small binary matroids."""
from itertools import permutations, product


def audit(cols, q):
    n = len(cols)
    p = range(n)
    masks = range(1 << n)
    bits = [1 << i for i in p]

    def scan(order, mask, contract=0):
        span = {0}
        result = 0
        for active in (contract, mask):
            result = 0
            for i in order:
                if active & bits[i] and cols[i] not in span:
                    result |= bits[i]
                    span |= {v ^ cols[i] for v in span}
        return result

    g = [scan(p, s) for s in masks]
    j = [scan(q, s) for s in masks]
    adj = [0]*n
    for s in masks:
        for v in p:
            if bits[v] & j[s] & ~g[s]:
                for u in range(v):
                    if (bits[u] & g[s] & ~j[s] and q.index(v) < q.index(u)
                            and scan(p, (g[s] ^ bits[u]) | bits[v]) & bits[v]):
                        adj[v] |= bits[u]

    # All disjoint A, B. Test isolation probabilities
    # as well as the deterministic witness lemma for every restriction.
    for sides in product(range(3), repeat=n):
        a, b = [sum(bits[i] for i in p if sides[i] == side) for side in (1, 2)]
        if not a or not b:
            continue
        isolated = expected = 0
        for s in masks:
            c = s & ~(a | b)
            d = c | (g[s] & b) | (j[s] & a)
            before = scan(q, b & s, c)
            after = scan(q, s, d)
            assert not after & ~before
            assert (before ^ after).bit_count() <= (d ^ c).bit_count()
            for v in p:
                if bits[v] & before:
                    neighbours = adj[v] & a
                    expected += (1 << n) >> neighbours.bit_count()
                    if not neighbours & s:
                        isolated += 1
                        assert not bits[v] & after
        assert isolated * (1 << n) == expected


if __name__ == '__main__':
    count = 0
    for cols in product(range(1, 4), repeat=4):
        for q in permutations(range(4)):
            audit(cols, q)
            count += 1
    for cols in ([1, 3, 2, 6, 4, 5], [0, 1, 0, 2, 3, 4]):
        audit(cols, tuple(reversed(range(6))))
        count += 1
    print(f'{count} matrix/order pairs passed all cuts and masks.')
