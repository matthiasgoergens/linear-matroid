"""Exact checks of the rare-bit amplification, including spiky posteriors."""
from fractions import Fraction as F
from itertools import product
from random import Random

from check_batch_repair import scan, vamos
from check_circuit_birth import binary


def check(lam, law):
    p = sum(weight*q for weight, q in law)
    assert lam <= p <= min(2*lam, F(1,2))
    beta = sum(weight*min(q, 1-q) for weight, q in law)
    v = sum(weight*q*(1-q) for weight, q in law)
    k = max(1, 1//(8*lam))
    assert F(1, 32) <= 1-(1-p)**k <= F(1,2)
    variance = error = 0
    for histories in product(law, repeat=k):
        prob = miss = F(1)
        for weight, q in histories:
            prob *= weight
            miss *= 1-q
        variance += prob*miss*(1-miss)
        error += prob*min(miss, 1-miss)
    assert variance == (1-p)**k-(1-p-v)**k
    assert error >= variance >= beta/(64*lam)


def masks(rank, rng):
    ground = list(range(8))
    basis = scan(rank, set(), rng.sample(ground, 8))
    def slack(a):
        return rank(a)-len(a & basis)
    samples = [set(rng.sample(ground, 4)) for _ in range(rng.randrange(2, 10))]
    budget = sum(map(slack, samples))
    assert slack(set.union(*samples)) <= budget
    assert slack(set.intersection(*samples)) <= budget


if __name__ == '__main__':
    count = 0
    for j in range(1, 7):
        lam = F(1, 2**j)
        for i in range(9):
            p = min(F(1,2), lam*(1+F(i,8)))
            for r in range(1, 9):
                q = p+(1-p)*F(r, 9)
                check(lam, [(p/q, q), (1-p/q, F(0))])
                count += 1
    rng = Random(65)
    for i in range(500):
        masks(vamos if i%2 else binary([rng.randrange(16) for _ in range(8)]), rng)
    print(count, 'conditional laws and 500 union/intersection slack checks')
