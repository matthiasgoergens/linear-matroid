"""Exhaust the rectangle uniqueness argument through binary 3 by 3."""
from itertools import combinations


def subsets(seq):
    for k in range(1, len(seq)+1):
        yield from combinations(seq, k)


def encode(rows, value):
    return sum(((row & value).bit_count() % 2) << i for i, row in enumerate(rows))


def check(n):
    unit = tuple(1 << i for i in range(n))
    indices = tuple(range(n))
    masks = {k: list(combinations(indices, k)) for k in range(1, n+1)}
    count = 0
    for basis in combinations(range(2*n), n):
        outside = tuple(i for i in range(2*n) if i not in basis)
        seen = {}
        for bits in range(1 << (n*n)):
            cols = unit + tuple((bits >> (j*n)) % (1 << n) for j in indices)
            inverse = {tuple((t & cols[i]).bit_count() % 2 for i in basis): t
                       for t in range(1 << n)}
            if len(inverse) != 1 << n:
                continue
            rows = tuple(inverse[tuple(int(i == j) for i in indices)] for j in indices)
            z = tuple(encode(rows, cols[j]) for j in outside)
            deps = tuple(((1 << j) ^ sum(1 << b for i, b in enumerate(basis)
                                         if v >> i & 1)) >> n
                         for j, v in zip(outside, z))

            def pivots(vectors):
                return next(s for s in masks[len(vectors)] if
                            len({encode(vectors, sum(unit[i] for i in t))
                                 for t in subsets(s)} | {0}) == 1 << len(s))

            left = {x: pivots([rows[i] for i in x]) for x in subsets(indices)}
            right = {y: pivots([deps[j] for j in y]) for y in subsets(indices)}
            for x, ir in left.items():
                for y, jc in right.items():
                    mask = sum(1 << (n*j+i) for i in ir for j in jc)
                    visible = tuple((z[j] >> i) & 1 for j in y for i in x)
                    key = x, y, ir, jc, visible, bits & ~mask
                    assert seen.setdefault(key, bits) == bits
                    count += 1
    return count


if __name__ == '__main__':
    print('Checked', sum(check(n) for n in range(1, 4)), 'basis and live-block choices.')
