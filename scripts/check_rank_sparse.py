"""Direct greedy-cut comparison on fields and Vamos extensions."""
from itertools import combinations
from random import Random
import check_rank_pair as samples
from rank_sparse import solve


def verify(rank, dates, ids, targets, rng, detailed=False):
    # Parallel copies ensure that dates have their own ground-set labels.
    n = len(dates)
    copies = dict(zip(range(-n, 0), dates, strict=True))
    def rk(s):
        return rank({copies.get(v, v) for v in s})
    keys = list(copies)
    def least(q):
        return [min(s, key=keys.index) for s in q]
    def greatest(q):
        return [max(s, key=keys.index) for s in q]
    def score(x, t):
        for j in range(1, n+1):
            s = set(t) | set(keys[j:])
            if rk(s | {x}) > rk(s):
                return j
        return n+1
    for k in range(1, min(n, 5)+1):
        got = solve(rk, set(keys), ids, targets, k, least, greatest, rng)
        for x, t in zip(targets, got, strict=True):
            best = max(score(x, a) for a in combinations(ids[1:], k))
            assert len(t) <= k and score(x, t) == best, (dates, ids, x, k, t, best)


if __name__ == '__main__':
    samples.verify = verify
    rng = Random(3489)
    for _ in range(100):
        samples.extension(rng)
    print('passed 100 Vamos extensions')
    for p in (2, 3, 7):
        for _ in range(100):
            samples.check(rng.randrange(2, 10), p, rng)
        print('passed 100 rank tables over GF', p)
