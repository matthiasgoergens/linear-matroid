"""Small exhaustive mask checks for notes/sampling/MATCHED_RATES.md."""
from math import prod, sqrt
from random import Random

TOL = 1e-10


def binary_rank(columns):
    pivots = {}
    for x in columns:
        while x:
            if x.bit_length() not in pivots:
                pivots[x.bit_length()] = x
                break
            x ^= pivots[x.bit_length()]
    return len(pivots)


def check(rank, orders, p):
    labels = range(len(p))
    masks = range(1 << len(p))
    prior = [1/6, 2/6, 3/6]

    def filter_bits(order, mask):
        pred = 0
        bits = [0] * len(p)
        for i in order:
            bits[i] = rank[pred | (1 << i)] - rank[pred]
            pred |= mask & (1 << i)
        return bits

    bits = [[filter_bits(o, m) for m in masks] for o in orders]
    posterior = [[sum(w * row[m][i] for w, row in zip(prior, bits))
                  for i in labels] for m in masks]

    def law(rates):
        return [prod(t if m >> i & 1 else 1-t for i, t in enumerate(rates))
                for m in masks]

    def survival(rates):
        mu = law(rates)
        return [sum(mu[m]*posterior[m][i] for m in masks) for i in labels]

    a = 0.05
    lo, hi = [a]*len(p), [1-a]*len(p)
    for _ in range(12):
        def step(x):
            return [min(1-a, a+1.1*q) for q in survival(x)]
        low, high = step(hi), step(lo)
        assert all(lo[i] <= low[i]+TOL and low[i] <= high[i]+TOL
                   and high[i] <= hi[i]+TOL for i in labels)
        assert sum(high)-sum(low) <= (1-a/2)*(sum(hi)-sum(lo))+TOL
        lo, hi = low, high

    mu, q = law(p), survival(p)
    assert abs(sum(p[i]*q[i] for i in labels) -
               sum(mu[m]*rank[m] for m in masks)) < TOL
    W = U = extra = 0
    for i in labels:
        L = Wi = Ui = 0
        for w, row in zip(prior, bits):
            f = sum(mu[m]*row[m][i] for m in masks)
            L += w*f*(1-f)
            boundary = 0
            for m in masks:
                h = sum(p[j]/(2-p[j]) for j in labels
                        if row[m][i] > row[m | (1 << j)][i])
                if h:
                    assert not row[-1][i]
                    Wi += w*mu[m]
                    Ui += w*mu[m]*h
                    boundary += mu[m]*sqrt(h)
            assert f*(1-f) <= boundary+TOL
        assert L*L <= Wi*Ui+TOL
        gain = sum(mu[m]*abs(posterior[m][i]-.5) for m in masks)-abs(q[i]-.5)
        assert gain*max(q[i], 1-q[i]) <= L+TOL
        W += Wi
        U += p[i]*Ui
        extra += p[i]*gain
    A = sum(t*(1-t)*v/(2-t) for t, v in zip(p, q))
    delta = sum(abs(t-min(1, 1.1*v)) for t, v in zip(p, q))
    assert U <= A+TOL
    assert extra <= 2*delta+sqrt(2.2*W*A)+TOL


if __name__ == '__main__':
    rng = Random(931)
    count = 0
    for n in range(1, 8):
        for k in range(n+1):
            columns = [rng.randrange(1 << k) for _ in range(n)]
            masks = range(1 << n)
            for rank in ([min(k, m.bit_count()) for m in masks],
                         [binary_rank(x for j, x in enumerate(columns)
                                      if m >> j & 1) for m in masks]):
                check(rank, [rng.sample(range(n), n) for _ in range(3)],
                      [rng.uniform(.05, .95) for _ in range(n)])
                count += 1
    print(f'Checked all masks in {count} instances')
