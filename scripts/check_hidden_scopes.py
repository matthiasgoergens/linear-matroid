"""Check both generator masks with arbitrary inactive rows and columns."""
from itertools import product
from collections import Counter


def thin(adj, rows, cols, price):
    chosen = set()
    for level in set(price[j] for j in cols):
        group = {j for j in cols if price[j] == level}
        covered = {i for i in rows if adj[i] & group}
        for j in sorted(group):
            if all(adj[i] & (group - {j}) for i in covered):
                group.remove(j)
        assert all(any(adj[i] & group == {j} for i in covered) for j in group)
        chosen.update(group)
    return chosen


def check(n=3):
    stats = Counter()
    v = range(n)
    subsets = [{i for i in v if mask >> i & 1} for mask in range(1, 1 << n)]
    for bits in range(1 << (n*n)):
        adj = [{j for j in v if bits >> (i*n+j) & 1} for i in v]
        rev = [{i for i in v if j in adj[i]} for j in v]
        for X, Y in product(subsets, repeat=2):
            # Include only active vertices incident to a request.
            if any(not adj[i] & Y for i in X) or any(not rev[j] & X for j in Y):
                continue
            for slots in product(v, repeat=len(Y)):
                b = dict(zip(sorted(Y), slots))
                C = thin(adj, X, Y, b)
                # Only b restricted to C is needed here.
                p = [min((b[j] for j in adj[i] & C), default=n-1) for i in v]
                R = thin(rev, Y, X, p)
                q = [max((p[i] for i in rev[j] & R), default=0) for j in v]
                assert all(p[i] == min(b[j] for j in adj[i] & Y) for i in X)
                assert all(q[j] == max(p[i] for i in rev[j] & X) <= b[j] for j in Y)
                stats['rectangles'] += 1
                if any(max(p[i] for i in rev[j]) > b[j] for j in Y):
                    stats['unsafe with all rows'] += 1
    return stats


if __name__ == '__main__':
    print(check())
