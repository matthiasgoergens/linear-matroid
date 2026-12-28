"""Exact LP and slot checks for two disjoint binary bases of size three."""
from collections import Counter
from fractions import Fraction
from itertools import product

from check_probe_packing import subsets
from check_reservation_paths import families


def packing(n, constraints):
    """Maximise sum(x), x >= 0, subject to binary mask sums <= integer bounds.

    Dictionary simplex with Bland's rule. Each constraint row expresses
    its basic variable as the last entry minus the nonbasic inner product.
    The last row does the same for the objective.
    """
    basic = list(range(n, n + len(constraints)))
    other = list(range(n))
    rows = [[Fraction(mask >> i & 1) for i in other] + [Fraction(bound)]
            for mask, bound in constraints]
    rows.append([Fraction(-1)] * n + [Fraction(0)])
    while True:
        improving = [(v, i) for i, v in enumerate(other) if rows[-1][i] < 0]
        if not improving:
            break
        _, col = min(improving)
        _, _, leave = min((rows[j][-1] / rows[j][col], v, j)
                          for j, v in enumerate(basic) if rows[j][col] > 0)
        pivot = rows[leave]
        scale = pivot[col]
        pivot[col] = Fraction(1)
        pivot = rows[leave] = [a / scale for a in pivot]
        for j, row in enumerate(rows):
            if j != leave and row[col]:
                c = row[col]
                row[col] = Fraction(0)
                rows[j] = [a - c*b for a, b in zip(row, pivot)]
        basic[leave], other[col] = other[col], basic[leave]

    # Check primal and dual feasibility and matching objectives independently.
    x = [Fraction(0)] * n
    y = [Fraction(0)] * len(constraints)
    for v, row in zip(basic, rows):
        if v < n:
            x[v] = row[-1]
    for v, c in zip(other, rows[-1]):
        if v >= n:
            y[v-n] = c
    assert min(x) >= 0 and min(y) >= 0
    for mask, bound in constraints:
        assert sum(a for i, a in enumerate(x) if mask >> i & 1) <= bound
    for i in range(n):
        assert sum(a for a, (mask, _) in zip(y, constraints) if mask >> i & 1) >= 1
    assert sum(x) == rows[-1][-1] == sum(a*b for a, (_, b) in zip(y, constraints))
    return x


def check_tables(m, low, high, stats):
    # Canonical order X first, then Y. Compare each outsider to each anchor.
    p = 3*m
    full = (1 << p)-1
    scenarios = []
    constraints = []
    for s in product(range(m+1), repeat=3):
        before = f = h = 0
        for t in range(m+1):
            for x in range(3):
                if s[x] == t:
                    after = before | (1 << x)
                    if low[after] > low[before]:
                        f |= 1 << x
                    if high[after] == high[before]:
                        h |= 1 << x
                    before = after
            if t < m:
                before |= 1 << (3+t)
        assert f.bit_count() + h.bit_count() >= m
        assert all(s[x] < m for x in range(3) if f >> x & 1)
        assert all(s[x] > 0 for x in range(3) if h >> x & 1)
        scenarios.append((s, f, h))
        cheap = sum(1 << (x*m+i) for x in range(3) for i in range(s[x], m))
        constraints.extend([(cheap, f.bit_count()), (full ^ cheap, h.bit_count())])

    # A winner still placed at least as early contributes to f in aggregate.
    # The analogous lower bound for h uses losers placed at least as late.
    for u, f, h in scenarios:
        for s, g, k in scenarios:
            early = sum(1 << x for x in range(3) if s[x] <= u[x])
            late = sum(1 << x for x in range(3) if s[x] >= u[x])
            assert (f & early).bit_count() <= g.bit_count()
            assert (h & late).bit_count() <= k.bit_count()

    weights = packing(p, constraints)
    assert 2*sum(weights) >= m
    assert all(sum(weights[x*m:(x+1)*m]) <= 1 for x in range(3))
    stats['tables'] += 1
    stats['scenarios'] += len(scenarios)
    stats['ordered pairs'] += len(scenarios)**2
    stats['constraints'] += len(constraints)
    stats[m, str(sum(weights))] += 1


def check(test=check_tables):
    stats = Counter()
    seen = set()
    bits = [1 << i for i in range(6)]
    for bases in families():
        sides = [a for a in bases if 63 ^ a in bases]
        if not sides:
            continue
        stats['matroids'] += 1
        ranks = [max((b & s).bit_count() for b in bases) for s in range(64)]
        for a in sides:
            for y in subsets(a):
                if not y:
                    continue
                stats['flags'] += 1
                z = a ^ y
                labels = [i for i in bits if not i & a] + [i for i in bits if i & y]
                masks = [0]
                for bit in labels:
                    masks += [s | bit for s in masks]
                low = tuple(ranks[s | z] - ranks[z] for s in masks)
                high = tuple(ranks[s] for s in masks)
                if (low, high) not in seen:
                    seen.add((low, high))
                    test(y.bit_count(), low, high, stats)
    print(stats)


if __name__ == '__main__':
    check()
