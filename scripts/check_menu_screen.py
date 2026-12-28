"""Exact finite checks of menu sampling and adaptive tree choice.

Use direct scans for all oracle calls. We test p=1/2 and a common charge
per instance to expose more choices on tiny examples. This tests correctness
and moments, not the multiscale schedule or its comparison cost.
"""
from math import ceil, log2
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_exchange_boundary import subsets


def check(order, rank, rng):
    ground = frozenset(order)
    masks = list(subsets(ground))
    r = rank(ground)

    def dual(s):
        return len(s) + rank(ground - s) - r

    def solve(oracle, seq, frozen, free):
        return scan(oracle, frozen, [x for x in seq if x in free])

    def request(u, oracle, seq, ref):
        rows = ref & u
        outside = ref - u
        cols = (ground - u) - ref
        free = frozenset(rows | cols)
        samples = {}
        for a in subsets(free):
            samples[a] = solve(oracle, seq, outside | (rows - a), a) & cols
        full = samples[free]
        k = len(full)
        z = [len(samples[a & free]) for a in masks]
        assert max(z) == k
        assert sum(2**(k-j) for j in z) * 8**k <= len(z) * 2**k * 7**k
        edges = [(b, x) for b in rows for x in cols
                 if seq.index(x) < seq.index(b) and oracle((ref - {b}) | {x}) == len(ref)]
        cover = min(len(a) for a in subsets(free)
                    if all(b in a or x in a for b, x in edges))
        assert sum(z) * 2 <= cover * len(z)
        assert sum(z) * 4 <= len(edges) * len(z)

        def certify(fixed, undecided):
            return solve(oracle, seq, outside | fixed, full | undecided) & undecided

        return z, certify

    options = {}
    for u in masks[1:]:
        options[u] = []
        for _ in range(2):
            b = scan(rank, set(), rng.sample(order, len(order)))
            a, win = request(u, rank, order, b)
            c, lose = request(u, dual, order[::-1], ground - b)
            options[u].append(([x+y for x, y in zip(a, c)], win, lose))
    truth = scan(rank, set(), order)
    h = ceil(log2(sum(2*(len(u)+1)**2 for u in options)/len(order)))
    for j in range(len(masks)):
        dp = {}
        for u, variants in options.items():
            z, win, lose = min(variants, key=lambda v: v[0][j])
            cost = (1+ceil(log2(log2(2+len(u)))))**3 * (2*h+z[j])
            children = []
            if len(u) > 1:
                left = min((a for a in subsets(u) if a != u and min(u) in a),
                           key=lambda a: dp[a][0] + dp[u-a][0])
                children = [left, u-left]
            dp[u] = (cost + sum(dp[a][0] for a in children), children, win, lose)

        def recover(u):
            _, children, win, lose = dp[u]
            yes, no = set(), set()
            for child in children:
                a, b = recover(child)
                yes.update(a)
                no.update(b)
            free = u - yes - no
            yes.update(win(yes, free))
            no.update(lose(no, free))
            assert yes <= truth and not (no & truth)
            return yes, no

        assert recover(ground) == (truth, ground-truth)
    return len(masks)


if __name__ == '__main__':
    rng = Random(2348)
    total = 0
    for bits in range(64):
        cols = [1, 2, 4, bits & 7, bits >> 3]
        table = {a: len(greedy(cols, (), a)) for a in subsets(range(5))}
        total += check(rng.sample(range(5), 5), lambda a: table[frozenset(a)], rng)
    total += check(rng.sample(range(8), 8), vamos, rng)
    print(total, 'shared masks passed')
