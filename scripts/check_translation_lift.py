"""Check a binary translation lift, including a child which is itself a lift."""
from itertools import combinations, product
from random import Random

from check_lattice_rounds import greedy
from check_shift_pairs import dot, rank

rng = Random(409)


def lift(child, k, full=True):
    """Child's two halves are bases on the low b bits."""
    b = len(child)//2
    assert rank(child[:b]) == rank(child[b:]) == b
    G = list(product(range(3), repeat=k))
    p = len(G)
    assert 2*b <= p
    vectors = list(product(G, range(2)))
    total = 10*b*p
    target, mates, selector = {}, {}, {}
    halves = [[], []]
    columns = []

    def put(v, h):
        halves[h].append(len(columns))
        columns.append(v)
        return len(columns)-1

    def char(s, m):
        return sum((1, 2, 3)[(dot(s, a)+m) % 3] << (2*i)
                   for i, a in enumerate(G))

    for j, c in enumerate(child):
        for i, (a, m) in enumerate(vectors):
            idx = 2*p*j+i
            target[j, a, m] = put(1 << idx, 0)
            mates[j, a, m] = put(1 << (6*b*p+idx), 0)
            for z in range(3):
                v = char(a, m) << (2*p*j)
                f = char(a, m+z)
                for r in range(b):
                    if c >> r & 1:
                        v |= f << (2*p*(2*b+r))
                if z == 2:
                    v |= 1 << (6*b*p+idx)
                selector[j, a, m, z] = put(v, int(z != 1 or j < b))
    assert len(columns) == 2*total
    if full:
        for h in halves:
            assert len(h) == rank(columns[i] for i in h) == total

    seen = set()
    shifts = G if full else rng.sample(G, 3)
    for t in shifts:
        def shift(j):
            # Multiply in GF(3^k).
            # The vectors G[j] encode polynomials modulo x^k+x+2 for k=2,
            # x^k+2x+1 for k=3, x^k+x+2 for k=4.
            coeff = {1: (0,), 2: (2, 1), 3: (1, 2), 4: (2, 1)}[k]
            digits = [0]*(2*k-1)
            for x, a in enumerate(G[j]):
                for y, u in enumerate(t):
                    digits[x+y] += a*u
            for x in reversed(range(k, len(digits))):
                for y, a in enumerate(coeff):
                    digits[x-k+y] -= a*digits[x]
            return tuple(x % 3 for x in digits[:k])

        assert t == G[0] or len({shift(j) for j in range(2*b)}) == 2*b
        early = list(mates.values())
        early += [selector[j, s, m, -dot(s, shift(j)) % 3]
                  for j in range(2*b) for s, m in vectors]
        # Decode the slope with the two selectors at each unit frequency.
        early_set = set(early)
        digits = []
        for s in range(k):
            unit = tuple(int(i == s) for i in range(k))
            code = next((z for z in (0, 1) if selector[1, unit, 0, z] in early_set), 2)
            digits.append((-code) % 3)
        assert tuple(digits) == shift(1)
        assert rank(columns[i] for i in early) == len(early)
        order = list(early)
        expected = set(early)
        for a, m in vectors:
            group = [target[j, tuple((x-y) % 3 for x, y in zip(a, shift(j))), m]
                     for j in range(2*b)]
            for pair in combinations(group, 2):
                assert pair not in seen
                seen.add(pair)
            perm = rng.sample(range(2*b), 2*b)
            order += [group[i] for i in perm]
            expected.update(group[i] for i in greedy(child, perm))
        known = set(order)
        order += [i for i in range(2*total) if i not in known]
        assert greedy(columns, order) == expected
    print('child labels', 2*b, 'parent labels', 2*total, 'shifts checked', len(shifts))
    return [columns[i] for h in halves for i in h]


if __name__ == '__main__':
    child = lift([1, 1], 1)
    lift([1, 2, 1, 3], 2)
    lift([1, 2, 4, 3, 5, 7], 3)
    lift(child, 4, full=False)
