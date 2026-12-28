"""Check safe reordering, optimality on small instances, and interaction examples."""
from itertools import permutations, product

from check_batch_repair import scan, vamos
from check_circuit_birth import binary


def check(rank, order, exhaustive=False):
    e = set(order)
    pos = {x: i for i, x in enumerate(order)}
    g = scan(rank, set(), order)
    edges = {(b, z) for b in g for z in e-g if rank(g-{b}|{z}) == len(g)}
    candidates = []
    if exhaustive:
        for v in permutations(order):
            bad = {(b, z) for b, z in edges if v.index(z) < v.index(b)}
            candidates.append((v, bad, scan(rank, set(), v)))

    def batch(c, d):
        a = e-c-d
        u, w = c-g, d & g
        allowed = {(b, z) for b, z in edges if b in w and z in u}
        keys = {x: (pos[x], 0) for x in a}
        for x in u:
            keys[x] = (max((pos[b] for b, z in edges if z == x and b in a), default=-1), 1)
        for x in w:
            keys[x] = (min((pos[z] for b, z in edges if b == x and z in a), default=len(e)), -1)
        q = sorted(c & g) + sorted(keys, key=lambda x: (*keys[x], x)) + sorted(d-g)
        assert {edge for edge in edges if q.index(edge[1]) < q.index(edge[0])} <= allowed
        b = scan(rank, set(), q)
        assert b-g <= u and g-b <= w
        h = len(b-g)
        # Restrict the second optimisation to exactly the wrong labels.
        assert scan(rank, g-w, [x for x in q if x in u|w]) == b & (u|w)
        seq = [x for x in order if x in a]
        spill = len((g & a) ^ scan(rank, c, seq))
        deficit = len(c)-rank(c)+rank(e)-rank(e-d)
        assert spill+deficit+2*h <= len(u)+len(w)
        for v, bad, other in candidates:
            if bad <= allowed and [x for x in v if x in a] == seq:
                assert len(other-g) <= h
        return h, spill

    return batch


if __name__ == '__main__':
    count = positive = 0
    cases = [(binary(cols), list(range(4)), True) for cols in product(range(4), repeat=4)]
    cases += [(binary([1, 2, 4, 3, 5, 6, 7]), [3, 1, 5, 2, 6, 0, 4], False),
              (vamos, [6, 1, 3, 7, 0, 2, 4, 5], False)]
    for rank, order, exhaustive in cases:
        test = check(rank, order, exhaustive)
        for flags in product(range(3), repeat=len(order)):
            h, spill = test({x for x in order if flags[x] == 1}, {x for x in order if flags[x] == 2})
            count += 1
            positive += h > 0

    # Both exchanges work separately. The simultaneous swap is a basis
    # but the untouched greedy answer changes.
    test = check(binary([1, 2, 4, 6, 8, 9, 3]), list(range(7)))
    assert test({5}, {0}) == test({6}, {1}) == (1, 0)
    assert test({5, 6}, {0, 1}) == (1, 2)
    # K4. Neither endpoint can move safely, yet forcing both works.
    assert check(binary([1, 2, 3, 4, 5, 6]), list(range(6)))({4, 5}, {0, 1}) == (0, 0)
    print(count, 'batches,', positive, 'positive savings, both interaction examples passed')
