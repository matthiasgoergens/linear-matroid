"""Exact hard-core bounds for conflicts with blocked endpoints."""
from collections import Counter
from math import comb


def check(left, right, pairs):
    n = left + right
    edges = [(u, left + v) for u, v in pairs]
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    # Coefficients indexed by activity exponent and unordered blocker counts.
    # On the right h stands for the blockers removed from the other endpoint.
    lhs, rhs = Counter(), Counter()
    count = 0
    for z in range(1 << n):
        b = [(z & nbr).bit_count() for nbr in adj]
        free = sum(1 << v for v in range(n) if not b[v])
        if z & ~free:
            continue
        count += 1
        size = z.bit_count()
        for u, v in edges:
            i, j = sorted((b[u], b[v]))
            lhs[size, i, j] += 1
        for v in range(n):
            a = (adj[v] & free).bit_count()
            for h in range(a + 1):
                i, j = sorted((b[v], h))
                rhs[size + h, i, j] += a * comb(a, h)
    assert not lhs - rhs, (edges, lhs - rhs)

    # Explicit expectations at activity 1/2. Clear denominators and cancel
    # the common partition function. Above max degree the cut is unchanged.
    def totals(terms):
        cutoff = [0] * (max(left, right) + 1)
        weighted = 0
        for (s, i, j), c in terms.items():
            mass = c * 2**(2*n - s)
            for k in range(j, len(cutoff)):
                cutoff[k] += mass
            weighted += mass * 3**(2*n - i - j)  # q = 1/3
        return cutoff + [weighted]

    assert all(x <= y for x, y in zip(totals(lhs), totals(rhs)))
    return count


if __name__ == '__main__':
    cases = []
    for m in (3, 4):
        for mask in range(1 << (3*m)):
            cases.append(check(3, m, [divmod(i, m) for i in range(3*m) if mask >> i & 1]))
    # Biclique, triangular staircase, cycle and crown.
    for keep in (lambda i, j: True, lambda i, j: i <= j,
                 lambda i, j: (i-j) % 8 <= 1, lambda i, j: i != j):
        cases.append(check(8, 8, [(i, j) for i in range(8) for j in range(8) if keep(i, j)]))
    print(len(cases), 'graphs and', sum(cases), 'independent sets passed')
