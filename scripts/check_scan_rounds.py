"""Test projected interval exposure for overlapping scans across two parents."""
from itertools import permutations, product
from random import Random
from math import log2

rng = Random(631)


def active_blocks(blocks, labels, local):
    before = frozenset()
    hits = 0
    for B in blocks:
        answers = set()
        for order in permutations(labels.intersection(B)):
            S = before
            out = {}
            for x in order:
                out[x] = local(x, S)
                S = S | {x}
            answers.add(tuple(sorted(out.items())))
        if len(answers) > 1:
            hits += 1
        before = before.union(labels.intersection(B))
    return hits


def packing(labels, local):
    # DP over prefix sets, either taking one label or packing a sensitive pair.
    dp = {frozenset(): 0}
    for i in range(len(labels)):
        for S, count in list(dp.items()):
            if len(S) != i:
                continue
            for x in labels - S:
                T = S | {x}
                dp[T] = max(dp.get(T, 0), count)
                for y in labels - T:
                    if local(x, S) != local(x, S | {y}) or local(y, S) != local(y, T):
                        U = T | {y}
                        dp[U] = max(dp.get(U, 0), count+1)
    return dp[labels]


def check():
    p = 5
    # Translated blocks of four positions with distinct velocities mod p.
    def blocks(j, v):
        return [set((j, i, (z+i*v) % p) for i in range(4)) for z in range(p)]
    universe = sorted(set.union(*(blocks(0, 0)+blocks(1, 0))))
    layouts = [blocks(0, v)+blocks(1, u) for v, u in product(range(p), repeat=2)]
    for _ in range(60):
        labels = frozenset(rng.sample(universe, 9))
        tests = {x: set(rng.sample(universe, rng.randrange(8))) for x in labels}
        def local(x, S):
            return len(tests[x] & S) % 2
        cap = packing(labels, local)
        cuts = set(rng.sample(range(1, len(labels)), rng.randrange(1, len(labels))))
        def bucket(x, S):
            return sum(i <= len(S) for i in cuts)
        hits = 0
        for layout in layouts:
            active = active_blocks(layout, labels, local)
            assert active <= cap
            hits += active
            assert active_blocks(layout, labels, bucket) <= len(cuts)
        assert p*hits <= len(layouts)*len(labels)**2
        assert hits*log2(p) <= 4*len(layouts)*len(labels)*cap.bit_length()
    print('checked', 60*len(layouts), 'two-parent layouts')


if __name__ == '__main__':
    check()
