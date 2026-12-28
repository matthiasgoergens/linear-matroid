"""Test paired transfer and the restricted interior of each detour over GF(2)."""
from itertools import product
from random import Random


def scan(cols, order):
    basis = {}
    wins = set()
    for i in order:
        v = cols[i]
        while v:
            p = v.bit_length()-1
            if p not in basis:
                basis[p] = v
                wins.add(i)
                break
            v ^= basis[p]
    return wins


def check(cols):
    # y_i = 2i, x_i = 2i+1. Reference pairs are parallel.
    m = len(cols)//2
    order = list(range(2*m))
    wins = scan(cols, order)
    good, missing = [], []
    for i in range(m):
        a = 2*i
        order[a], order[a+1] = a+1, a
        other = scan(cols, order)
        order[a], order[a+1] = a, a+1
        if wins-other == {a} and other-wins == {a+1}:
            good.append(i)
            if not (cols[a+1] >> i) & 1:
                missing.append(i)

    # Exhaust both orientations at every slice, with the same fixed defects.
    for flips in product(range(2), repeat=m):
        perm = [j ^ flips[j//2] for j in order]
        found = scan(cols, perm)
        assert found-wins == {2*i+1 for i in good if flips[i]}
        assert wins-found == {2*i for i in good if flips[i]}

    for i in missing:
        # Original fundamental graph, only earlier added and later lost labels.
        allowed = {2*i, 2*i+1} | {x for x in wins if x%2 and x < 2*i} | {
            y for y in order if not y%2 and y not in wins and y > 2*i}
        seen = {2*i}
        stack = list(seen)
        while stack:
            a = stack.pop()
            for b in allowed-seen:
                x, y = (a, b) if a%2 else (b, a)
                if x%2 and not y%2 and (cols[x] >> (y//2)) & 1:
                    stack.append(b)
                    seen.add(b)
        assert 2*i+1 in seen
    return len(missing)


if __name__ == '__main__':
    rng = Random(908)
    count = detours = 0
    for m in range(1, 9):
        vectors = (product(range(1 << m), repeat=m) if m <= 3 else
                   ([rng.randrange(1 << m) for _ in range(m)] for _ in range(400)))
        for xs in vectors:
            cols = [v for i, x in enumerate(xs) for v in (1 << i, x)]
            detours += check(cols)
            count += 1
    print(count, 'matrices and', detours, 'missing diagonal detours passed')
