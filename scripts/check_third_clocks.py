"""Exhaust small incidence graphs and integrate heterogeneous third clocks.

Run with python3 -B scripts/check_third_clocks.py. All comparisons use integers
or exact rationals, with ln(2) kept symbolic in the integral identities.
"""

from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement
from math import comb, factorial


def margin(rows, columns):
    """Columns are bit masks of neighbours. Repeated columns count separately."""
    best = 0
    for s in range(1 << rows):
        score = s.bit_count()
        if score <= best:
            continue
        for col in columns:
            if (col & s).bit_count() >= 3:
                score -= 1
                if score <= best:
                    break
        best = max(best, score)
    return best


def check_graphs(rows, count):
    # Reciprocal of a partial sum for exp(d/2) bounds exp(-d/2) from above.
    unit = 10**10
    pay = []
    for d in range(count + 1):
        lower = sum(F(d**i, (1 << i) * factorial(i)) for i in range(16))
        pay.append(-(-unit // lower))

    # All columns of degree < 3 have identical effect on both sides. Replace
    # them by blanks and ignore column permutations. Every other multiset
    # of up to 'count' columns is represented, including repeated columns.
    heavy = [x for x in range(1 << rows) if x.bit_count() >= 3]
    checked = 0
    for length in range(count + 1):
        for columns in combinations_with_replacement(heavy, length):
            degrees = [sum((c >> i) & 1 for c in columns) for i in range(rows)]
            if sum(pay[d] for d in degrees) > unit * margin(rows, columns):
                raise AssertionError((rows, columns, degrees))
            checked += 1
    print(f'K_{{{rows},{count}}} checked {checked:,} reduced graphs '
          f'covering {1 << (rows * count):,} labelled graphs.')


def check_trees():
    for h in range(4):
        rows = 2 << h
        columns = [1, 2]
        for level in range(1, h+1):
            width = 2 << level
            for i in range(0, rows, width):
                columns.extend([((1 << width) - 1) << i] * 2)
        if len(columns) != rows or margin(rows, columns) != 2:
            raise AssertionError((h, columns))
    print('Tree margins equal two at heights 0 through 3.')


@cache
def tail_integral(weights, k, cap):
    """E min(cap,1/T_k) for independent T_i uniform on [0,1/w_i].

    Integrate the chance of >= k arrivals before 1/p from p=0 to cap.
    On each dyadic interval the probabilities are 1 or w_i/p. Expand
    the at-least-k probability by inclusion-exclusion. Return the
    constant and the coefficient of ln(2).
    """
    constant = F(0)
    log = F(0)
    low = min(weights)
    constant += min(cap, low)  # every clock has arrived
    while low < cap:
        high = 2 * low
        required = k - sum(w >= high for w in weights)
        if required <= 0:
            constant += high - low
        else:
            elementary = [F(1)]
            for w in weights:
                if w < high:
                    elementary.append(F(0))
                    for j in range(len(elementary)-1, 0, -1):
                        elementary[j] += w * elementary[j-1]
            for j in range(required, len(elementary)):
                a = (-1)**(j-required) * comb(j-1, required-1) * elementary[j]
                if j == 1:
                    log += a
                else:
                    constant += a * (low**(1-j) - high**(1-j)) / (j-1)
        low = high
    return constant, log


def check_clocks():
    grid = [F(1, 2**i) for i in range(5)]
    cases = 0
    for size in range(3, 8):
        for weights in combinations_with_replacement(grid, size):
            # 1/T_3 is unbounded. Integrate to max weight, then add the tail.
            a, b = tail_integral(weights, 3, max(weights))
            elementary = [F(1)]
            for w in weights:
                elementary.append(F(0))
                for j in range(len(elementary)-1, 0, -1):
                    elementary[j] += w * elementary[j-1]
            for j in range(3, size+1):
                a += ((-1)**(j-3) * comb(j-1, 2) * elementary[j]
                      * max(weights)**(1-j) / (j-1))
            rhs = [tail_integral(weights[:i] + weights[i+1:], 2, w)
                   for i, w in enumerate(weights)]
            if (2*a, 2*b) != tuple(map(sum, zip(*rhs))):
                raise AssertionError(('leave-one-out', weights, a, b, rhs))
            # For the clipped integral the cap is 1. Bound ln 2 on either side.
            c, d = tail_integral(weights, 3, F(1))
            if 2 * (c + max(d * F(7, 10), d * F(2, 3))) > sum(weights):
                raise AssertionError(('clipped', weights, c, d))
            cases += 1
    print(f'Checked {cases:,} exact third-clock integrals and leave-one-out sums.')


def binary_tree(h):
    """Pair blocks in opposite halves. Omit the root, then add identity."""
    leaves = 1 << h
    rows = 2 * leaves
    adjacency = [0] * rows
    for side in (0, 1):
        dest = (1 - side) * leaves
        for level in range(1, h):
            width = 2 << level
            for start in range(side * leaves, (side+1) * leaves, width):
                for i in range(start, start + width):
                    for j in (dest, dest+1):
                        adjacency[i] |= 1 << j
                        adjacency[j] |= 1 << i
                dest += 2
    return [x | (1 << i) for i, x in enumerate(adjacency)]


def check_binary():
    for h in range(1, 9):
        matrix = binary_tree(h)
        n = len(matrix)
        for i, row in enumerate(matrix):
            square = 0
            for j, other in enumerate(matrix):
                if (row >> j) & 1:
                    assert (other >> i) & 1
                    square ^= other
            assert square == 1 << i
        assert sum(x.bit_count() <= 2*h + 3 for x in matrix) >= n//2
        if h <= 3:
            assert margin(n, matrix) <= 4
    print('Binary involution, symmetry and degree at heights 1–8, margins at 1–3.')


if __name__ == '__main__':
    check_clocks()
    check_trees()
    check_graphs(4, 8)
    check_graphs(5, 5)
    check_graphs(6, 4)
    check_binary()
