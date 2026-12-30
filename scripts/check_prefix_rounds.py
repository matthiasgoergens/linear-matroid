"""Exact leaf moments, randomly grouped translations and slope decoding."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from random import Random

from check_lattice_rounds import greedy, matrix


@lru_cache(None)
def moment(empty, single, double, t):
    if t == 0:
        return Fraction(1)
    total = empty+single+double
    # A random pair remains, its orientation is still fair.
    ans = 0
    for i, m in enumerate((empty, single, double)):
        if m:
            counts = [empty, single, double]
            counts[i] -= 1
            ans += m*Fraction(2+3*i, 8)*moment(*counts, t-1)
    return ans/total


def moments():
    cases = 0
    for b in range(4, 41, 4):
        for double in range(1+b//2):
            for single in range(1+b-2*double):
                for t in range(1, b//4+1):
                    assert moment(b-double-single, single, double, t) <= Fraction(3,4)**t
                    cases += 1
    return cases


def groups():
    # One-dimensional height-one instance. Use all full batches,
    # including short fibres, to exercise the projection identity.
    rng = Random(553)
    p, width, height, b = 4, 24, 80, 4
    c = 1+p*p
    n = width*height
    edges = {(i,i) for i in range(n)}
    for v in range(1,p+1):
        for x,z in product(range(width-v), range(height-c+v*v)):
            i = x*height+z
            edges.add((i,i+v*height+c-v*v))
    cols = matrix(n, edges)
    count = 0
    for v in range(1,p+1):
        fibres = defaultdict(list)
        for x,z in product(range(width-v), range(height-c+v*v)):
            fibres[2*v*x+z].append(x*height+z)
        row = set(sum(fibres.values(), []))
        shift = n+v*height+c-v*v
        order = sorted(set(range(n))-row)
        expected = set(order)
        for score in sorted(fibres, reverse=True):
            rows = fibres[score]
            rng.shuffle(rows)
            for start in range(0,len(rows),b):
                batch = rows[start:start+b]
                flips = [rng.randrange(2) for _ in batch]
                wins = [i+s*shift for i,s in zip(batch,flips)]
                losses = [i+(1-s)*shift for i,s in zip(batch,flips)]
                rng.shuffle(wins)
                order.extend(wins+losses)
                expected.update(wins)
                count += 1
        order.extend(sorted(set(range(n,2*n))-{i+shift for i in row}))
        assert greedy(cols, order) == expected
    return count


def slopes():
    count = 0
    for b,p,h in product((1,4,13), (2,5,9), (4,7)):
        B = 4*b
        W,H = B*p*h,3*B*p*p*h
        for t in range(1,p+1):
            def score(y,z):
                assert y%b == 0 and 0 <= y < W-B*t
                assert 2*t*(b-1) <= z < H-B*(2*p*p-t*t)
                return 2*t*y+z
            tests = [score(b,6*b*p-(2*j+1)*b) > score(0,6*b*p)
                     for j in range(1,p)]
            assert sum(tests)+1 == t
            count += len(tests)
    return count


if __name__ == '__main__':
    print(moments(), 'moments,', groups(), 'groups,', slopes(), 'slope probes')
