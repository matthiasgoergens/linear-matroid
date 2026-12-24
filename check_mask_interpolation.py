"""Verify directed simultaneous exchanges for small equal-weight signatures."""
from functools import cache
from itertools import combinations
from random import Random

from check_four_masks import scan


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m -= b


def subsets(m):
    s = m
    while s:
        yield s
        s = (s - 1) & m


def certificate(cols, rows, rects):
    @cache
    def search(xs, ys, remaining):
        if not xs:
            return True
        first = xs & -xs
        for i in bits(remaining):
            inside, outside = rects[i]
            if not inside & first:
                continue
            for x in subsets(xs & inside):
                if not x & first:
                    continue
                for y in subsets(ys & outside):
                    if x.bit_count() != y.bit_count():
                        continue
                    minor = [cols[j] & y for j in bits(x)]
                    if len(scan(minor, range(len(minor)))[0]) == len(minor):
                        if search(xs ^ x, ys ^ y, remaining ^ (1 << i)):
                            return True
        return False

    return search((1 << len(cols)) - 1, rows, (1 << len(rects)) - 1)


def check(v, codes, weights):
    order = range(len(v))
    score = lambda j: sum(weights[i] for i in bits(codes[j]))
    predicted = sorted(order, key=score, reverse=True)
    g, _ = scan(v, order)
    h, deps = scan(v, predicted)
    x = sorted(g - h)
    y = sum(1 << i for i in h - g)
    # Contract common winners by forgetting their coordinates.
    cols = [deps[j] & y for j in x]
    strict = [sum(1 << i for i in bits(col) if codes[i] != codes[j])
              for col, j in zip(cols, x)]
    assert all(score(i) > score(j) for col, j in zip(strict, x) for i in bits(col))
    assert len(scan(strict, range(len(x)))[0]) == len(x)
    rects = []
    slack = 0
    for i in range(len(weights)):
        a = {j for j in order if codes[j] >> i & 1}
        slack += len(scan(v, sorted(a))[0]) - len(g & a)
        rects.append((sum(1 << p for p, j in enumerate(x) if j in a),
                      sum(1 << j for j in bits(y) if j not in a)))
    assert len(x) <= slack
    assert certificate(cols, y, rects)
    return len(x), cols != strict


if __name__ == '__main__':
    rng = Random(771)
    changed = misses = 0
    for _ in range(5000):
        k = rng.randint(5, 10)
        j = rng.randint(2, k - 2)
        codes = [sum(1 << i for i in s) for s in combinations(range(k), j)]
        n = rng.randint(6, 18)
        rank = rng.randint(2, n - 1)
        # Large random terms and a unique binary tie breaker.
        weights = [(rng.randrange(-8, 9) << k) + (1 << i) for i in range(k)]
        pool = rng.sample(codes, rng.randint(2, min(len(codes), n)))
        d, diff = check([rng.getrandbits(rank) for _ in range(n)],
                        rng.choices(pool, k=n), weights)
        misses += d
        changed += diff
    assert changed
    print(f'5000 cases, {misses} assigned misses, {changed} triangular changes')
