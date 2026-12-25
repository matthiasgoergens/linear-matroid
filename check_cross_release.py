"""Exhaust conditional release families and their exact biased measures."""
from itertools import combinations_with_replacement
from random import Random

from check_boundary import greedy


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


def check(q, answers):
    masks = range(1 << q)
    jumps = [j for j in masks if j.bit_count() <= 2]
    hits = [set().union(*(answers[s | j] for j in jumps)) for s in masks]
    families = nonempty = 0
    tight = set()
    for r in masks:
        n = r.bit_count()
        assert len(answers[r]) == n
        missed = {x: [] for x in answers[r]}
        for t in subsets(r):
            assert answers[t] <= answers[r]
            for x in answers[t] - hits[r ^ t]:
                missed[x].append(t)
        for x, family in missed.items():
            families += 1
            nonempty += bool(family)
            assert all((a & b).bit_count() >= 3
                       for a, b in combinations_with_replacement(family, 2))
            for d in (4, 5):
                # With bias 1/d, every subset of size i has mass
                # (d-1)^(n-i) / d^n. Compare to 1/d^3 using integers.
                mass = sum((d-1)**(n-t.bit_count()) for t in family)
                assert mass * d**3 <= d**n
                if mass * d**3 == d**n:
                    tight.add((r, x, d))
    return families, nonempty, tight


def uniform(q):
    # In U(q,2q) with all outsiders cheaper, F(T) takes |T| outsiders.
    answers = [set(range(q, q+t.bit_count())) for t in range(1 << q)]
    return check(q, answers)[2]


if __name__ == '__main__':
    assert uniform(3) == {(7, 5, 4), (7, 5, 5)}
    # At the boundary bias 1/4, four out of five is also tight.
    assert (31, 8, 4) in uniform(5)
    assert (31, 8, 5) not in uniform(5)
    rng = Random(904)
    trials = 200
    total = positive = 0
    for trial in range(trials):
        q = rng.randint(1, 8)
        columns = [1 << i for i in range(q)]
        columns.extend(rng.randrange(1 << q) for _ in range(rng.randint(1, 2*q)))
        order = list(range(len(columns)))
        rng.shuffle(order)
        if trial % 2:
            order.sort(key=lambda x: x < q)
        answers = [greedy(columns, [i for i in range(q) if not s & (1 << i)], order)
                   for s in range(1 << q)]
        count, active, _ = check(q, answers)
        total += count
        positive += active
    assert positive
    print(trials, 'binary matroids,', total, 'conditional families,', positive,
          'nonempty, plus uniform tight examples at ranks 3 and 5')
