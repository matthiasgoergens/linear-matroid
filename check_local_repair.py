"""Check local repair on all [I|A] with A binary 3 by 3, all cost orders."""
from itertools import permutations
from check_boundary import greedy


def check():
    n = 6
    ids = range(n)
    cases = repaired = 0
    for mask in range(512):
        cols = [1, 2, 4] + [(mask >> (3*j)) & 7 for j in range(3)]
        cuts = [[b] + [x for x in range(3, n) if cols[x] & (1 << b)]
                for b in range(3)]
        for order in permutations(ids):
            w = order.index
            winners = {min(c, key=w) for c in cuts}
            opt = greedy(cols, (), order)
            assert winners <= opt
            d = max(1, max(sum(x in cuts[b] and w(b) > w(x) for b in range(3))
                           for x in range(3, n)))
            assert d*len(winners) >= 3
            if d == 1:
                assert winners == opt
                repaired += 1
            cases += 1
    print(cases, 'orders passed,', repaired, 'with local bound one')


if __name__ == '__main__':
    check()
