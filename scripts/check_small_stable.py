"""Test the sorted-pool reduction with direct greedy scans."""
from itertools import combinations, product
from random import Random
from check_rank_profile import scan, greedy, vamos


def sets(xs, t):
    for k in range(min(t, len(xs)) + 1):
        for s in combinations(xs, k):
            yield frozenset(s)


def check(rank, order, B):
    B = frozenset(B)
    E = frozenset(order)
    X = E - B

    def dual(s):
        return len(s) + rank(E - s) - len(B)

    def win(r, fixed, live, seq):
        return frozenset(scan(r, fixed, [x for x in seq if x in live]))

    rev = order[::-1]
    truth = win(rank, set(), E, order)
    f = {a: win(rank, B-a, X | a, order) & X for a in sets(B, len(B))}
    g = {c: win(dual, X-c, B | c, rev) & B for c in sets(X, len(X))}
    stable = {(a, c) for a, c in f.items() if g[c] == a}
    total = 0
    for t in range(1, min(len(B), len(X)) + 1):
        u = frozenset().union(*(win(rank, B-a, X, order) for a in sets(B, t)))
        v = frozenset().union(*(win(dual, X-c, B, rev) for c in sets(X, t)))
        pool = [x for x in order if x in u | v]
        found = set()
        for a in sets(v, t):
            c = win(rank, B-a, u | a, pool) & X
            assert c == f[a]
            rows = win(dual, X-c, v | c, pool[::-1]) & B
            assert rows == g[c]
            if rows == a:
                found.add((a, c))
        assert found == {(a, c) for a, c in stable if len(a) <= t}
        A, C = (frozenset().union(*part) for part in zip(*found))
        assert (A, C) in stable and C <= truth and not A & truth
        for j in range(len(order)+1):
            p = set(order[:j])
            assert rank(p) - len(((B-A) | C) & p) <= max(0, rank(p) - len(B & p) - t)
        total += 1
    return total


if __name__ == '__main__':
    total = 0
    for r in range(1, 5):
        for B in combinations(range(5), r):
            for extras in product(range(1 << r), repeat=5-r):
                it = iter(extras)
                cols = [1 << B.index(i) if i in B else next(it) for i in range(5)]
                total += check(lambda s: len(greedy(cols, (), s)), list(range(5)), B)
    rng = Random(81)
    for _ in range(300):
        order = rng.sample(range(8), 8)
        total += check(vamos, order, scan(vamos, set(), rng.sample(range(8), 8)))
    print(total, 'projection batches checked')
