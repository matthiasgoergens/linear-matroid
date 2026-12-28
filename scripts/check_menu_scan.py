"""Exact local checks of the noisy scan, including capped and tied probes."""
from itertools import product
from fractions import Fraction as F


def scan(weights, v, tau):
    # v is the length of the violating prefix in threshold order.
    total = sum(weights)
    t = tau
    end = probes = 0
    while True:
        probes += 1
        j = 1
        while sum(weights[:j]) < t*total:
            j += 1
        if j > v:
            break
        end = j
        if t == 1:
            break
        t = min(2*t, 1)
    after = [w/2 if i < end else w for i, w in enumerate(weights)]
    r = sum(weights[:end])/total
    u = sum(weights[:v])/total
    assert end <= v and u <= 2*r + tau
    assert probes <= 1 + r/tau
    assert sum(after) == total*(1-r/2)
    assert all(x == y for x, y in zip(weights[v:], after[v:]))


if __name__ == '__main__':
    count = 0
    for m in range(1, 6):
        for weights in product([F(1), F(2), F(4)], repeat=m):
            for v in range(m+1):
                for tau in [F(1, 17), F(1, 8), F(2, 9), F(3, 4), F(1)]:
                    scan(weights, v, tau)
                    count += 1
    print(count, 'weighted scan cases')
