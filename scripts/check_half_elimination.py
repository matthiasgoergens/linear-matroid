"""Exhaust half-reservations on [I_3|A] with three binary columns.

Use a fixed order on relabelled columns. Enumerate pairs of bases to
implement greedy on the two-colour union without a union oracle.
"""
from collections import Counter
from itertools import combinations, permutations, product


def independent(cols):
    span = {0}
    for col in cols:
        if col in span:
            return False
        span |= {v ^ col for v in span}
    return True


def check():
    stats = Counter()
    labels = range(6)
    types = set()
    for a, b, d in product(range(8), repeat=3):
        for cols in permutations((1, 2, 4, a, b, d)):
            bases = tuple(tuple(int(i in t) for i in labels)
                          for t in combinations(labels, 3)
                          if independent(cols[i] for i in t))
            types.add(bases)
    for bases in types:
        real = max(bases)
        colours = {tuple(x+y for x, y in zip(u, v)): (u, v)
                   for u, v in product(bases, repeat=2)}
        pivot = {i for i in range(5) if real[i:i+2] == (1, 0)
                 and real[:i]+(0, 1)+real[i+2:] in bases}
        for mask in range(64):
            inside = [i for i in labels if mask >> i & 1]
            outside = [i for i in labels if i not in inside]
            pairs = [i for i in pivot if i in inside and i+1 in inside]
            h = len(inside)-2*len(pairs)
            # First copies, then both exterior copies consecutively,
            # then second copies. A colour assignment can swap clones.
            def score(c):
                return ([c[i] >= 1 for i in inside], [c[i] for i in outside],
                        [c[i] == 2 for i in inside])
            got = max(colours, key=score)
            assert sum(abs(got[i]-2*real[i]) for i in outside) <= h
            for j in range(1, 7):
                gap = 2*sum(real[:j])-sum(got[:j])
                assert 0 <= gap <= h + int(j-1 in pairs)
            if h == 0:
                # Project onto the inside using the recovered exterior.
                lifts = [c for c in bases if all(2*c[i] == got[i] for i in outside)]
                tight = []
                for bits in product((0, 1), repeat=len(inside)):
                    part = {i for i, flag in zip(inside, bits) if flag}
                    if 2*max(sum(c[i] for i in part) for c in lifts) == len(part):
                        tight.append(part)
                recovered = [i for i, j in combinations(inside, 2)
                             if all((i in t) == (j in t) for t in tight)]
                assert recovered == pairs
                assert all(j == i+1 for i, j in combinations(inside, 2)
                           if all((i in t) == (j in t) for t in tight))
            stats[h] += 1
    return len(types), sum(stats.values()), sorted(stats.items())


if __name__ == '__main__':
    print(check())
