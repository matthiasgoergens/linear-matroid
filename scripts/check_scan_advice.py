"""Check the actual projected minors at each possible prefix of the shift."""
from check_shift_pairs import columns, dot, rank
from itertools import product


def add(i, d):
    return tuple((x+y) % 3 for x, y in zip(i, d))


def check(k):
    group, labels, left, right, _, selectors = columns(k)
    cases = 0
    for d in group:
        for h in range(k+1):
            frequencies = [(s, b) for s, b in labels if not any(s[:h])]
            u = 3**(k-h)
            for p in product(range(3), repeat=h):
                L = [(i, b) for i, b in labels if i[:h] == p]
                R = [(i, b) for i, b in labels if i[:h] == add(p, d[:h])]
                # Quotient by mates and outside target coordinate vectors.
                keep = sum(left[x] for x in L) | sum(right[x] for x in R)
                early = [selectors[s, b, -dot(s, d) % 3] & keep
                         for s, b in frequencies]
                assert rank(early) == 2*u
                assert rank(early + [left[x] for x in L]) == 4*u
                for i, b in L:
                    other = add(i, d), b
                    assert other in R
                    assert rank(early + [left[i, b] ^ right[other]]) == 2*u
                cases += 1
    return cases


if __name__ == '__main__':
    print(sum(check(k) for k in (1, 2, 3)), 'projected switch minors')
