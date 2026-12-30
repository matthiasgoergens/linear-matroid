"""Enumerate the coupled sparse examples and check digit scans."""
from fractions import Fraction as F
from itertools import product
from random import Random
from check_gap_replay import span

rng = Random(34910)


def sparse(h):
    n = 2**h
    cols = [1 << i for i in range(h+1)] + [n+x for x in range(n)]
    rules = []
    for _ in range(20):
        rules.append([(x, rng.randrange(h+1), rng.randrange(n))
                      for x in rng.sample(range(n), n)])
    won = [0]*len(rules)
    changes = [0]*len(rules)
    count = 0
    for leaf in range(n):
        choices = [range((leaf >> b) << b, ((leaf >> b)+1) << b)
                   for b in reversed(range(h+1))]
        for draws in product(*choices):
            count += 1
            slots = [h]*n
            first = [n]*len(rules)
            for i, x in enumerate(draws):
                a = h-i
                slots[x] = a
                order = []
                for t in range(h+1):
                    order.extend(h+1+y for y, s in enumerate(slots) if s == t)
                    order.append(t)
                for w in range(h):
                    assert cols[w] not in span(cols, order[:order.index(w)])
                assert all(y >> s == leaf >> s for y, s in enumerate(slots))
                assert slots.index(min(slots)) >> a == leaf >> a
                for k, rule in enumerate(rules):
                    j = next((j for j, (y, b, _) in enumerate(rule)
                              if slots[y] <= b), n)
                    assert j <= first[k]
                    changes[k] += j < first[k]
                    first[k] = j
                    pointer = rule[j][2] if j < n else 0
                    won[k] += pointer >> a == leaf >> a
    for w, c in zip(won, changes):
        assert w <= 2*(count+c)
        assert c*c <= 2*(h+1)*count**2
    return count


def code(a, k):
    z = 1
    while z**k <= a:
        z += 1
    return (z-1, *(a // z**i % z for i in reversed(range(k))))


def digits():
    for k in range(1, 6):
        codes = [code(a, k) for a in range(400)]
        assert codes == sorted(set(codes))
        for _ in range(500):
            values = rng.choices(codes, k=100)
            answer = min(values)
            prefix = ()
            for i, target in enumerate(answer):
                bands = [rng.randrange(10) for _ in values]
                bands[values.index(answer)] = target
                # The state threshold is the upper end of the digit interval.
                chosen = min(b for b, v in zip(bands, values)
                             if v[:i+1] <= prefix+(b,))
                prefix += (chosen,)
            assert prefix == answer


if __name__ == '__main__':
    print('Coupled paths:', [sparse(h) for h in range(1, 5)])
    digits()
    print('2500 witnessed digit scans passed')
