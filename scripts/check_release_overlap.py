"""Check row-release overlap bounds with exact probabilities on binary matroids."""
from fractions import Fraction
from itertools import permutations, product
from random import Random

from check_boundary import greedy


def check(q, outsiders, order):
    cols = [1 << i for i in range(q)] + list(outsiders)
    fixed = [{i for i in range(q) if not s & (1 << i)} for s in range(1 << q)]
    answers = [greedy(cols, c, order) for c in fixed]
    truth = answers[-1]
    win = [0] * len(cols)
    boundary = [0] * len(cols)
    for s, contracted in enumerate(fixed):
        f = answers[s]
        assert f <= truth and len(f) + len(contracted) == q
        basis = contracted | f
        w = set()
        for i in contracted:
            # Each label outside the hyperplane spanned by basis - i
            # can replace i. Keep the cheapest in the given strict order.
            first = next(x for x in order if greedy(cols, basis - {i}, [x]))
            larger = answers[s | (1 << i)]
            assert larger == f | {first} and first not in f
            w.add(first)
        assert w <= truth - f
        mass = 3 ** len(contracted)
        for x in f:
            win[x] += mass
        for x in w:
            boundary[x] += mass

    p = Fraction(1, 4)
    mu = [Fraction(c, 4**q) for c in win]
    h = [Fraction(c, 4**q) for c in boundary]
    assert sum(mu) == p*q
    overlap = sum(u*u for u in mu)
    cross = sum(u*v for u, v in zip(mu, h))
    lhs = (1-p) * ((1+p)*p*q / 2 - overlap)
    assert lhs <= cross
    assert max(0, lhs)**2 <= cross**2 <= overlap * sum(h)
    return lhs > 0


if __name__ == '__main__':
    count = positive = 0
    for q, m in [(1, 1), (2, 2), (3, 2)]:
        for outsiders in product(range(1 << q), repeat=m):
            for order in permutations(range(q+m)):
                positive += check(q, outsiders, order)
                count += 1
    print(count, 'exhaustive ordered instances,', positive, 'positive lower bounds')
    rng = Random(136)
    positive = 0
    for _ in range(500):
        q = rng.randint(4, 9)
        m = rng.randint(1, 2*q)
        outsiders = [rng.randrange(1 << q) for _ in range(m)]
        positive += check(q, outsiders, rng.sample(range(q+m), q+m))
    print('500 random instances,', positive, 'positive lower bounds')
    # Dense cheap outsiders can make projections overlap heavily enough
    # that the positive-part operation matters.
    positive = 0
    q = 12
    for _ in range(4):
        outsiders = [(1 << q)-1, 0x555, 0x333, 0x0f0] + [rng.randrange(1 << q) for _ in range(q-4)]
        positive += check(q, outsiders, list(range(q, 2*q)) + list(range(q)))
    print('4 outsider-first instances,', positive, 'positive lower bounds')
