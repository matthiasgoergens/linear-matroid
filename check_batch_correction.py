"""Exhaust the common sample mask for each ordered problem.

Rank scans stand in for batched solves and comparisons. Check each restoration,
its conditional moments, and the external winner lists for every cut.
"""
from itertools import permutations
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_exchange_boundary import subsets


def check(order, basis, rank):
    e = frozenset(order)
    x = e - basis
    cache = {}

    def face(a, c):
        if (a, c) not in cache:
            cache[a, c] = frozenset(scan(rank, basis-a, [i for i in order if i in a|c]))
        return cache[a, c]

    truth = face(basis, x)
    k = len(truth - basis)
    totals = {}

    def restore(a, c, source, missing, dual):
        # The source is a primal basis on the smaller face.
        ground = a | c
        frozen = basis-a
        if dual:
            start = ground - missing - source
            def r(z):
                return len(z) + rank(frozen | (ground-z)) - len(basis)
        else:
            start = source
            def r(z):
                return rank(frozen | z) - len(frozen)
        assert r(start) == len(start) == r(ground)
        seq = order[::-1] if dual else order
        light = frozenset(i for i in missing if any(
            seq.index(i) < seq.index(j) and r((start-{j}) | {i}) == len(start)
            for j in start))
        # The reconstruction has corank exactly len(light) in this polarity.
        live = start | light
        winners = scan(r, set(), [i for i in seq if i in live])
        assert len(live) - len(winners) == len(light)
        got = ground - winners if dual else frozenset(winners)
        assert got == face(a, c)
        return got, light

    for sample in subsets(e):
        s, t = sample & basis, sample & x
        f = face(s, t)
        g, u = restore(basis, t, f, basis-s, True)
        h, v = restore(s, x, f, x-t, False)
        _, w = restore(basis, x, h, basis-s, True)
        _, z = restore(basis, x, g, x-t, False)
        assert len(f & x) <= min(len(g & x), len(h & x))
        assert max(len(g & x), len(h & x)) <= k
        undecided_rows = (s-h) | w
        undecided_cols = (g & t) | z
        live = undecided_rows | undecided_cols
        assert len(live) <= 2*k + len(w) + len(z)
        fixed = basis - undecided_rows
        assert fixed | scan(rank, fixed, [i for i in order if i in live]) == truth
        for j, light in enumerate((u, v, w, z)):
            # Condition on the coins of the opposite side.
            key = j, t if j % 2 == 0 else s
            acc = totals.setdefault(key, [0, 0, 0])
            acc[0] += 1
            acc[1] += len(light)
            acc[2] += len(light)**2

        # Use the same mask as a cut. Restore internal challengers after
        # pruning all external losers of the cross-only problem.
        cols = face(s, x-t) & x
        rows = (basis-s) - face(basis-s, t)
        lo = h & sample
        hi = g & sample
        assert face(s, t | cols) == h
        assert face(s | rows, t) == g & (sample | rows)
        assert lo <= truth & sample <= hi
        assert len(hi-lo) <= len(rows) + len(cols)
    for count, first, second in totals.values():
        assert first <= count * 2*k
        assert second <= count * (4*k*k + 2*k)


def test():
    for mask in range(64):
        columns = [1, 2, 4, mask & 7, mask >> 3]
        table = {a: len(greedy(columns, (), a)) for a in subsets(range(5))}
        for order in permutations(range(5)):
            check(order, frozenset(range(3)), table.__getitem__)
    rng = Random(930220)
    for _ in range(100):
        basis = frozenset(scan(vamos, set(), rng.sample(range(8), 8)))
        check(rng.sample(range(8), 8), basis, vamos)
    print('7680 ordered binary and 100 Vamos cases passed, all 271360 masks')


if __name__ == '__main__':
    test()
