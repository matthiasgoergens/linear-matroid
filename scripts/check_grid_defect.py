"""Every price partition against every layout partition on small matroids."""
from itertools import combinations
from random import Random

from check_batch_repair import vamos
from check_boundary import greedy


def check(n, rank, rng):
    e = frozenset(range(n))
    ranks = {frozenset(s): rank(set(s)) for i in range(n+1)
             for s in combinations(e, i)}
    bases = {s for s, r in ranks.items() if len(s) == r == ranks[e]}
    layout, price = (rng.sample(range(n), n) for _ in range(2))
    pre = [frozenset(layout[:i]) for i in range(n+1)]
    cheap = [frozenset(price[:i]) for i in range(n+1)]
    partitions = [[0] + [i for i in range(1,n) if m & (1 << (i-1))] + [n]
                  for m in range(1 << (n-1))]

    # Lexicographic greedy by direct maximisation over bases.
    def solve(bs, seq):
        return max(bs, key=lambda b: tuple(x in b for x in seq))

    grids = []
    for cuts in partitions:
        seq = [x for a,b in zip(cuts,cuts[1:]) for x in price if x in pre[b]-pre[a]]
        grids.append((cuts, seq, solve(bases, seq)))

    groups = changes = savings = 0
    for hidden in partitions:
        face = {b for b in bases if all(len(b & cheap[i]) == ranks[cheap[i]]
                                       for i in hidden)}
        d = [ranks[p]-max(len(p & b) for b in face) for p in pre]
        for cuts,seq,A in grids:
            Y = solve(face, seq)
            changes += len(A-Y)
            best = {0: 0}
            for j,b in enumerate(cuts[1:],1):
                costs = []
                for i,a in enumerate(cuts[:j]):
                    block = pre[b]-pre[a]
                    outside = ranks[pre[a] | (block-A)] - ranks[pre[a]]
                    cost = d[b] + (outside if i+1 < j else 0)
                    assert len((A-Y) & block) <= cost
                    costs.append(best[a]+cost)
                    groups += 1
                best[b] = min(costs)
            assert len(A-Y) <= best[n]
            savings += best[n] < sum(d[i] for i in cuts)
    return groups, changes, savings


if __name__ == '__main__':
    rng = Random(791)
    results = [check(8, vamos, rng)]
    for _ in range(20):
        cols = [rng.randrange(8) for _ in range(6)]
        results.append(check(6, lambda s: len(greedy(cols, (), s)), rng))
    print('intervals, changes, strict savings:', *(sum(x) for x in zip(*results)))
