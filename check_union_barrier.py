"""Check union membership directly from independence, and mixed orders."""
from itertools import combinations, permutations


def projections(m):
    anchors = list(range(2*m))
    p = list(range(2*m, 3*m))
    x = list(range(3*m, 4*m))
    b = list(range(4*m, 8*m))
    quotas = [(set(anchors + p[:j] + b[:2*j]), 2*m+j) for j in range(m+1)]

    def independent(s):
        return len(s) <= 4*m and all(len(s & a) <= q for a, q in quotas)

    assert independent(set(b)) and independent(set(anchors + p + x))
    tests = 0
    for slots in combinations(range(2*m), m):
        seq = list(anchors)
        for j in range(2*m):
            seq.append(p[sum(h < j for h in slots)] if j in slots
                       else x[j-sum(h < j for h in slots)])
        union = set()
        for c in combinations(b, 2*m-1):
            chosen = set(c)
            for e in seq:
                if independent(chosen | {e}):
                    chosen.add(e)
                    union.add(e)
            tests += 1
        for i in range(m):
            assert (p[i] in union) == (slots[i]-i <= i)
    return tests


def mixing(m):
    orders = list(permutations(range(m)))
    for f in orders:
        for g in orders:
            h = [min(a, b) for a, b in zip(f, g)]
            diff = 0
            for i in range(m):
                lose = sum(a < i for a in h) > i
                assert lose == any((a < i) != (b < i) for a, b in zip(f, g))
                diff += lose
            assert sum(a != b for a, b in zip(f, g)) <= 2*diff
    return len(orders)**2


if __name__ == '__main__':
    print(sum(projections(m) for m in range(1, 4)), 'projection scans')
    print(mixing(5), 'pairs of orders')
