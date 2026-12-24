"""Exhaust all orders and all pairs of reference matrices over GF(2)."""
from itertools import permutations, product
from check_boundary import greedy


def check(r, t):
    eye = tuple(1 << i for i in range(r))
    matrices = list(product(range(1 << r), repeat=t))
    ranks = {a: len(greedy(a, (), range(t))) for a in matrices}
    comparisons = 0
    for order in permutations(range(r+t)):
        masks = tuple(sum(1 << b for b in range(r) if order.index(x) < order.index(b))
                      for x in range(r, r+t))
        key = {a: tuple(x & m for x, m in zip(a, masks)) for a in matrices}
        best = {}
        for a in matrices:
            best[key[a]] = min(best.get(key[a], r), ranks[a])
        answers = {a: greedy(eye+a, (), order) for a in matrices}
        for a, g in answers.items():
            assert len(g.difference(range(r))) == best[key[a]]
            for c, h in answers.items():
                diff = tuple(x ^ y for x, y in zip(key[a], key[c]))
                assert len(g-h) <= best[diff]
                comparisons += 1
    return comparisons


if __name__ == '__main__':
    print(sum(check(*dims) for dims in [(2, 2), (2, 3), (3, 2)]), 'matrix pair orders passed')
