"""Check every hidden partition of seeded layouts, including every grid shift."""
from itertools import combinations
from random import Random

from check_batch_repair import vamos
from check_boundary import greedy


def check(n, rank, rng):
    e = frozenset(range(n))
    ranks = {frozenset(s): rank(set(s)) for i in range(n+1)
             for s in combinations(e, i)}
    bases = {s for s, r in ranks.items() if len(s) == r == ranks[e]}
    order = rng.sample(range(n), n)
    layout = rng.sample(range(n), n)
    pre = [frozenset(layout[:i]) for i in range(n+1)]
    tight = {b: {i for i, p in enumerate(pre) if len(p & b) == ranks[p]} for b in bases}
    true = {b: {i for i in range(n+1) if len(b & set(order[:i])) ==
                ranks[frozenset(order[:i])]} for b in bases}
    score = {b: sum(1 << (n-i) for i, x in enumerate(order) if x in b) for b in bases}

    def solve(cuts):
        return max((b for b in bases if cuts <= tight[b]), key=score.get)

    def diameter(a, b):
        pieces = {x & (pre[b]-pre[a]) for x in bases if {a,b} <= tight[x]}
        return max(len(x-y) for x in pieces for y in pieces)

    diam = {(a,b): diameter(a,b) for a,b in combinations(range(n+1), 2)}
    trials = 0
    for length in (1, 2, 4, 8):
        for offset in range(length):
            cuts = set(range(offset, n, length)) | {0,n}
            answer = solve(cuts)
            for mask in range(1 << (n-1)):
                hidden = {0,n} | {i for i in range(1,n) if mask & (1 << (i-1))}
                rounded = cuts & hidden
                cost = 0
                intermediate = cuts.copy()
                h = sorted(hidden)
                for a,b in zip(h, h[1:]):
                    if b-a >= length:
                        rounded.update((a,b))
                        for i in (a,b):
                            if i not in intermediate:
                                cost += min(abs(i-j) for j in intermediate)
                                intermediate.add(i)
                        cost += diam[a,b]
                    elif any(a < i < b for i in cuts):
                        rounded.add(a)
                        i, = (j for j in cuts if a < j < b)
                        cost += (1 + (a not in cuts)) * (i-a)
                target = solve(rounded)
                assert len(answer-target) <= cost
                # All compatible price prefixes at once, for each witness.
                for x in bases:
                    if hidden <= tight[x]:
                        assert true[x] <= true[target]
                trials += 1
    return trials


if __name__ == '__main__':
    rng = Random(7921)
    trials = check(8, vamos, rng)
    for _ in range(32):
        cols = [rng.randrange(16) for _ in range(7)]
        trials += check(7, lambda s: len(greedy(cols, (), s)), rng)
    print(trials, 'hidden partition and shifted grid checks')
