"""Check permutation leaf separation and the disabled central pair example."""
from itertools import permutations, combinations, product
from math import factorial


def leaves(m):
    # A comparison leaf containing two orders contains every extension
    # of their common comparisons, including unions of prefixes.
    blocks = [[frozenset((('d', j), ('x', i), ('y', i), ('c', j)))
               for i, j in enumerate(p)] for p in permutations(range(m))]
    orders = [tuple(next(a for a in b if a[0] == label)
                    for b in order for label in 'dxyc') for order in blocks]
    prefs = [[set(order[:i]) for i in range(4*m+1)] for order in orders]
    for h, p in enumerate(permutations(range(m))):
        for mask in range(1 << m):
            # f = E - C on singletons
            def coeff(a):
                label, i = a
                if label in 'dc':
                    return 1 if label == 'd' else -1
                return 0 if mask >> i & 1 else (1 if label == 'y' else -1)

            assert all(sum(map(coeff, cut)) >= 0 for cut in prefs[h])
            possible = 0
            for z, q in enumerate(permutations(range(m))):
                for i in range(m):
                    if mask >> i & 1 or p[i] == q[i]:
                        continue
                    # Find a common ideal with negative slack.
                    cut = prefs[h][4*i+2]
                    k = q.index(p[i])
                    other = prefs[z][4*max(k, i)]
                    assert min(sum(map(coeff, cut & other)),
                               sum(map(coeff, cut | other))) < 0
                    break
                else:
                    possible += 1
            assert possible == factorial(mask.bit_count())


def central(m):
    for y in combinations(range(2*m), m):
        x = sorted(set(range(2*m)) - set(y))
        ok = all(b < a for a, b in zip(x, y))
        success = True
        for k in range(1, m+1):
            for i, j in product(combinations(x, k), combinations(y, m+1-k)):
                # Between s and t, C's lead is one less the count of
                # unclosed X intervals and already opened Y intervals.
                deficit = max(1 - sum(a >= cut for a in i) - sum(b < cut for b in j)
                              for cut in range(2*m+1))
                assert (deficit <= 0) == (max(i) > min(j))
                success &= deficit <= 0
        assert success == ok


if __name__ == '__main__':
    for n in range(1, 6):
        leaves(n)
        central(n)
    print('Both constructions passed for m = 1 through 5')
