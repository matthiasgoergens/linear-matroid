"""Exhaust the three product laws in the band edit lemma on small matroids."""
from fractions import Fraction as F
from math import prod
from random import Random

from matched_rates import binary_rank

floor = F(39, 100)


def check(ranks, orders, p):
    labels = range(len(p))
    masks = range(1 << len(p))

    def tests(mask, order):
        out = [0]*len(p)
        before = 0
        for i in order:
            out[i] = ranks[before | (1 << i)] - ranks[before]
            before |= mask & (1 << i)
        return out

    table = [list(zip(*(tests(s, order) for order in orders))) for s in masks]

    def law(rates):
        prob = [prod(x if s >> i & 1 else 1-x for i, x in enumerate(rates))
                for s in masks]
        means = [sum(prob[s]*sum(table[s][i]) for s in masks)/len(orders)
                 for i in labels]
        rank = sum(prob[s]*ranks[s] for s in masks)
        assert rank == sum(x*y for x, y in zip(rates, means))
        return means, rank

    q, _ = law(p)
    raised = [max(x, floor) for x in p]
    edited = [floor if y <= floor else x for x, y in zip(raised, q)]
    u, high_rank = law(raised)
    v, final_rank = law(edited)
    assert final_rank <= high_rank
    saving = 0
    for i in labels:
        assert u[i] <= min(q[i], v[i])
        credit = (p[i]-floor if p[i] <= floor else
                  (p[i]-floor)*max(0, 1-q[i]/floor))
        saving += credit
        assert edited[i] + v[i] + credit <= (p[i] + q[i] +
                (edited[i]*v[i]-raised[i]*u[i])/floor)
    assert sum(edited) + sum(v) + saving <= sum(p) + sum(q)
    return any(x < y for x, y in zip(edited, p)) and any(x > y for x, y in zip(edited, p))


if __name__ == '__main__':
    rng = Random(7148)
    count = mixed = 0
    for n in range(2, 9):
        for k in range(1, n):
            for _ in range(3):
                cols = [rng.randrange(1 << k) for _ in range(n)]
                masks = range(1 << n)
                for ranks in ([min(s.bit_count(), k) for s in masks],
                              [binary_rank(x for i, x in enumerate(cols) if s >> i & 1)
                               for s in masks]):
                    orders = [rng.sample(range(n), n) for _ in range(3)]
                    p = [F(rng.randrange(1, 10), 10) for _ in range(n)]
                    mixed += check(ranks, orders, p)
                    count += 1
    print(f'{count} exact checks including {mixed} with both increases and decreases')
