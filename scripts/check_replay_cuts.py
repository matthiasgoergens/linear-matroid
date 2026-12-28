"""Exact local replay check for every monotone predicate through four bits."""
from fractions import Fraction as Q
from itertools import permutations
from math import factorial


def replay(n):
    end = (1 << n) - 1
    orders = list(permutations(range(n)))
    edges = [(s, s | (1 << i)) for s in range(end) for i in range(n)
             if not (s >> i) & 1]
    tested = 0
    for table in range(2, 1 << (1 << n), 2):
        if not (table >> end):
            continue
        f = [(table >> s) & 1 for s in range(end + 1)]
        if any(f[s] > f[t] for s, t in edges):
            continue
        # Uniform random switch order. Count the unique first trigger.
        freq = [0] * n
        for order in orders:
            s = 0
            for i in order:
                s |= 1 << i
                if f[s]:
                    freq[i] += 1
                    break
        for inside in range(end + 1):
            outside = end ^ inside
            b = inside.bit_count()
            crossing = Q(sum(freq[i] for i in range(n) if outside >> i & 1),
                         factorial(n))
            hit = Q(0)
            for s in range(end + 1):
                if s & outside or f[s] or not f[s | outside]:
                    continue
                # Probability of this particular bit pattern under arcsine bias.
                j = s.bit_count()
                hit += Q(factorial(2*j)*factorial(2*(b-j)),
                         4**b*factorial(j)*factorial(b-j)*factorial(b))
            assert crossing**2 <= 64*(1+b)*hit**2
            if b == 0:
                assert crossing == hit
            tested += 1
    return tested


if __name__ == '__main__':
    print(sum(map(replay, range(1, 5))), 'predicate/cut pairs checked')
