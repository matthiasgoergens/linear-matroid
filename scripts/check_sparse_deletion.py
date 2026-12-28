"""Exact finite check of sparse deletion rounding on every subgraph of K_{3,2}.

Run with python3 scripts/check_sparse_deletion.py. Vertex and edge sets use separate
bit masks. The benchmark is the cheapest feasible deletion in the full graph,
so checking it implies the inequality for every feasible benchmark.
"""

from fractions import Fraction
from itertools import product
from math import lcm


ROWS = range(3)
COLS = range(3, 5)
VERTICES = range(5)
EDGES = list(product(ROWS, COLS))
SETS = range(1 << len(VERTICES))
GRAPHS = range(1 << len(EDGES))
TAU = Fraction(1, 4)
GRID = (Fraction(0), Fraction(1, 2), Fraction(1))


def edge_mask(predicate):
    return sum(1 << k for k, (i, j) in enumerate(EDGES) if predicate(i, j))


SURVIVE = [edge_mask(lambda i, j: not (d & ((1 << i) | (1 << j)))) for d in SETS]
STARS = [edge_mask(lambda i, j: j == c) for c in COLS]
VALID = [[all((g & SURVIVE[d] & star).bit_count() <= 2 for star in STARS)
          for d in SETS] for g in GRAPHS]


def probability(z, scale):
    p = z / (1 - TAU)
    return Fraction(1) if p >= 1 else min(Fraction(1), scale * p / (1 - p))


def check_prices(z, lam):
    probs = [probability(z[i], lam if i in ROWS else 1 / (4 * lam)) for i in VERTICES]
    h = lcm(*(p.denominator for p in probs))
    units = [int(h * p) for p in probs]
    fee = [sum(h - units[i] for i in VERTICES if d & (1 << i)) for d in SETS]
    best = [min(fee[d] for d in SETS if VALID[g][d]) for g in GRAPHS]
    minimizers = [[d for d in SETS if VALID[g][d] and fee[d] == best[g]]
                  for g in GRAPHS]

    # s = t/(2h). Odd t sample the h equiprobable open intervals exactly.
    # Even t cover all interior boundary cases, which have probability zero.
    def threshold(t):
        rows = sum(1 << i for i in ROWS if 2 * units[i] >= t)
        cols = sum(1 << i for i in COLS if 2 * units[i] > 2 * h - t)
        return rows | cols

    outcomes = {threshold(t) for t in range(1, 2 * h)}
    intervals = [threshold(t) for t in range(1, 2 * h, 2)]
    expected = [sum((d | a).bit_count() for a in intervals) for d in SETS]
    light = edge_mask(lambda i, j: z[i] + z[j] < 1 - TAU)
    for g in GRAPHS:
        bound = sum(units) + best[g]
        for victims in SETS:
            f = g & SURVIVE[victims] & light
            for d in minimizers[f]:
                fixed = victims | d
                for a in outcomes:
                    if not VALID[g][fixed | a]:
                        raise AssertionError(('infeasible', z, lam, g, victims, f, d, a))
                if expected[fixed] > h * victims.bit_count() + bound:
                    raise AssertionError(('cost', z, lam, g, victims, f, d, best[g]))


def main():
    count = 0
    for lam in (Fraction(1, 4), Fraction(1, 2), Fraction(1)):
        for z in product(GRID, repeat=len(VERTICES)):
            check_prices(z, lam)
            count += len(GRAPHS) * len(SETS)
    print(f'Passed {count:,} graph, price, scale and victim combinations.')


if __name__ == '__main__':
    main()
