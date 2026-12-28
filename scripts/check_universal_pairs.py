"""uv run --with scipy scripts/check_universal_pairs.py
Find a small distribution by LP, then verify it on every cut with fractions.
"""
from fractions import Fraction
from itertools import combinations, permutations
from scipy.optimize import linprog
from check_batch_repair import vamos
from check_circuit_birth import binary


def check(name, rank, left, right, m):
    ground = sorted(left | right)
    assert rank(ground) == rank(left) == len(left) == rank(right) == len(right)
    x, y = sorted(left-right), sorted(right-left)
    matchings = [list(zip(a, b)) for a in combinations(x, m) for b in permutations(y, m)]
    rows = []
    for i in range(1 << len(ground)):
        s = {v for j, v in enumerate(ground) if i >> j & 1}
        slack = 2*rank(s) - len(s & left) - len(s & right)
        rows.append([sum((u in s) != (v in s) for u, v in p) for p in matchings] + [-slack])
    total = [1]*len(matchings) + [0]
    result = linprog([0]*len(matchings) + [1], A_ub=rows, b_ub=[0]*len(rows),
                     A_eq=[total], b_eq=[1])
    assert result.success
    z = [Fraction(float(a)).limit_denominator(100000) for a in result.x]
    assert min(z) >= 0 and sum(z[:-1]) == 1
    assert all(sum(a*b for a, b in zip(row, z)) <= 0 for row in rows)
    if name == 'affine':
        assert z[-1] == Fraction(2*m, 7)
    print(name, 'pairs', m, 'support', sum(a > 0 for a in z[:-1]), 'factor', z[-1])


if __name__ == '__main__':
    for size in (3, 4):
        check('affine', binary([8+i for i in range(8)]), {0,1,2,4}, {3,5,6,7}, size)
        check('Vamos', vamos, {0,2,4,6}, {1,3,5,7}, size)
        check('staircase', binary([1,2,4,8,1,3,7,15]), set(range(4)), set(range(4,8)), size)
    check('overlap', binary([1,2,4,8,3,5,9]), {0,1,2,3}, {0,4,5,6}, 3)
