"""Check all witness orders for the 45-key plane example over F_5."""
from itertools import combinations, permutations


def vector(i):
    return tuple(int(k == i) for k in range(6))


def rank(rows):
    basis = {}
    for row in rows:
        for i in range(6):
            x = row[i]
            if not x:
                continue
            if i not in basis:
                basis[i] = [(u * pow(x, -1, 5)) % 5 for u in row]
                break
            row = [(u - x * v) % 5 for u, v in zip(row, basis[i])]
    return len(basis)


E = set(range(6))
planes = {p: tuple(map(vector, p)) for p in combinations(range(6), 2)}
swaps = set()
tested = 0


def check(order):
    global tested
    rows = []
    r = 0
    for k, name in enumerate(order):
        rows.extend(planes[name])
        new = rank(rows)
        assert new - r == (2 if k < 2 else 0)
        r = new
    tested += 1


for four in combinations(range(6), 4):
    a, b, c, d = four
    for s in (1, 2):
        planes[four + (s,)] = tuple(
            tuple((int(j == i) + s * int(j == c) + z * s * int(j == d)) % 5
                  for j in range(6)) for i, z in ((a, 1), (b, 2)))
    outside = tuple(sorted(E.difference(four)))
    candidates = list(combinations(four, 2)) + [four + (1,), four + (2,)]
    for triple in combinations(candidates, 3):
        if any(len(x) == len(y) == 2 and set(x).intersection(y)
               for x, y in combinations(triple, 2)):
            continue
        for order in permutations(triple):
            check(order)
            swaps.update(order[1:])
            assert rank(planes[order[0]] + planes[order[1]] + planes[outside]) == 6
    for B in combinations(four, 2):
        C = tuple(sorted(set(four).difference(B)))
        for third in (C, four + (1,)):
            assert rank(planes[outside] + planes[B] + planes[third]) == 6

assert len(planes) == 45 and swaps == set(planes)
print(tested, "binary triple prefixes checked, all 45 keys swapped")
