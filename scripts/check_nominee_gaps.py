"""Check the potential over every prefix state, using exact permutation weights."""
from collections import Counter
from itertools import combinations
from math import factorial
from random import Random

from check_short_release import span


def check(cols, q, order):
    b = frozenset(range(q))
    free = {}
    for j in range(q+1):
        for rows in combinations(b, j):
            r = frozenset(rows)
            space = span(cols[i] for i in b-r)
            c = set()
            for x in order:
                if cols[x] not in space:
                    c.add(x)
                    space |= {v ^ cols[x] for v in space}
            free[r] = c
    positions = {x: j+1 for j, x in enumerate(y for y in order if y in free[b])}
    for d in [1, 2, 4]:
        gaps = {r: [0, *sorted(positions[x] for x in c), q+1] for r, c in free.items()}
        phi = {r: sum(min(d, v-u) for u, v in zip(s, s[1:])) for r, s in gaps.items()}
        bill = 0
        for r, c in free.items():
            z = {next(iter(free[r | {i}]-c)) for i in b-r}
            occ = Counter(sum(y < positions[x] for y in gaps[r]) for x in z)
            charge = d * sum(k for k in occ.values() if k >= 4*d)
            gain = sum(phi[r | {i}] - phi[r] for i in b-r)
            assert charge <= 2*gain
            bill += factorial(len(r))*factorial(q-len(r))*charge
        assert bill <= factorial(q)*2*q*(q+1-phi[frozenset()])


if __name__ == '__main__':
    rng = Random(719)
    for q in range(4, 10):
        units = [1 << j for j in range(q)]
        check(units*2, q, list(range(2*q)))
        for _ in range(10):
            check(units + rng.choices(range(2**q), k=q), q, rng.sample(range(2*q), 2*q))
    print("All prefix states on 66 binary inputs, ranks 4 through 9, passed")
