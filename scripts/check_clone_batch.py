"""Finite checks for CLONE_BATCH.md. Run with stock Python 3."""
from itertools import permutations, product


def rank(columns):
    """Exact elimination over the rationals without division."""
    basis = {}
    for v in columns:
        for i, w in sorted(basis.items()):
            if v[i]:
                v = tuple(w[i]*x - v[i]*y for x, y in zip(v, w))
        if any(v):
            basis[next(i for i, x in enumerate(v) if x)] = v
    return len(basis)


def selectors():
    for r in [1, 2, 4, 8]:
        def sign(i, j):
            return (-1)**((i & j).bit_count() % 2)

        units = [tuple(int(i == j) for j in range(2*r)) for i in range(2*r)]
        for d in range(r):
            cols = []
            for s in range(r):
                u = tuple(sign(i, s) for i in range(r))
                cols.append(u + tuple(sign(d, s)*x for x in u))
            assert rank(cols + units[:r]) == 2*r
            for i, j in product(range(r), repeat=2):
                assert rank(cols + [units[i], units[r+j]]) == r+2-int(i ^ j == d)


def hidden():
    for b in range(1, 5):
        edges = list(product(range(b), range(b, 2*b)))
        for mask in range(1 << len(edges)):
            asked = [(i, j) for k, (i, j) in enumerate(edges) if mask >> k & 1]
            front = sorted({i for i, j in asked})
            rest = sorted(set(range(b)) - set(front))
            right = list(range(b, 2*b))
            p, q = front+rest+right, front+right+rest
            assert all(q.index(i) < q.index(j) for i, j in asked)
            assert len(set(p[:b]) - set(q[:b])) == b-len(front)


def check():
    # Two groups of three, with optional local quotas plus a global quota.
    groups = (range(3), range(3, 6))
    orders = list(permutations(range(6)))
    times = {p: [p.index(i) for i in range(6)] for p in orders}
    count = 0
    for caps, quota in [((3, 3), 3), ((1, 3), 2), ((2, 2), 3)]:
        def greedy(p):
            basis = set()
            for i in p:
                if len(basis) < quota and len(basis.intersection(groups[i//3])) < caps[i//3]:
                    basis.add(i)
            return basis
        bases = {p: greedy(p) for p in orders}
        for p in orders:
            w = times[p]
            # No prior relations, then two compatible precedence chains.
            for chains in [[], [p[::2], p[1::2]]]:
                for anchors in product(*groups):
                    t = [2*w[x] if x in anchors else
                         2*w[anchors[x//3]]+1 if w[anchors[x//3]] < w[x] else -1
                         for x in range(6)]
                    for chain in chains:
                        for x, y in zip(chain, chain[1:]):
                            t[y] = max(t[x], t[y])
                    # Topological tie order computed from the chains alone.
                    tie = tuple(sorted(range(6))) if not chains else sum(chains, ())
                    q = tuple(sorted(range(6), key=lambda i: (t[i], tie.index(i))))
                    for z in bases[q] - bases[p]:
                        g = z//3
                        x = min(set(groups[g]) - bases[p], key=w.__getitem__)
                        assert not w[x] <= w[anchors[g]] <= w[z]
                    count += 1
    return count


if __name__ == '__main__':
    selectors()
    hidden()
    print('Passed selector ranks, hidden batches and', check(), 'proxy orders.')
