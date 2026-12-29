"""Check support, rank accounting and repair for all marked subsets."""
from collections import Counter
from random import Random

from check_batch_cover import subsets
from check_packet_splice import greedy


def trial(rng, n):
    E = set(range(n))
    dim = rng.randint(1, n)
    cols = [rng.randrange(1 << dim) for _ in range(n)]
    G = greedy(cols, range(n))
    W = greedy(cols, rng.sample(range(n), n))
    if rng.getrandbits(1):
        W = {x for x in E if rng.getrandbits(1)}
    pred = []
    for y in range(n):
        parents = {x for x in range(y) if rng.random() < .35}
        pred.append(parents.union(*(pred[x] for x in parents)))

    def rank(T):
        return len(greedy(cols, T))

    def failures(R):
        out = set()
        for z in E-W-R:
            S = {y for y in W if all(x < z for x in pred[y]-R)}
            support = R | set(range(z)) | S
            if rank(support | {z}) > rank(support):
                out.add(z)
        return out

    def supports(R):
        for z in E-W-R:
            S = {y for y in W if all(x < z for x in pred[y]-R)}
            if rank(R | S | {z}) > rank(R | S):
                return False
        return True

    assert supports(G-W)
    stats = Counter(instances=1)
    for R in subsets(E):
        u = sorted(E, key=lambda x: (max((pred[x] | {x})-R, default=-1), x))
        pos = {x: i for i, x in enumerate(u)}
        gap = {y: max((pos[x] for x in pred[y]), default=-1) for y in W}
        v = sorted(E, key=lambda x: (gap.get(x, pos[x]), pos[x]))
        U, V = greedy(cols, u), greedy(cols, v)
        # Prefix by R to implement contraction. Ignore picks inside R.
        F = greedy(cols, sorted(R) + [x for x in v if x not in R])-R-W
        assert F == failures(R)
        assert len(G-W) + len(W & G & R) <= len(V-U) + rank(R) + len(F)
        assert supports(R) == (not F)
        assert supports(R | F)
        assert rank(R | F) == rank(R) + len(F)
        stats['subsets'] += 1
        stats['outsiders'] += len(E-W-R)
        stats['failures'] += len(F)
    return stats


if __name__ == '__main__':
    rng = Random(20261230)
    counts = Counter()
    for size in range(1, 9):
        for _ in range(64):
            counts.update(trial(rng, size))
    assert counts['failures'] > 0
    print(dict(counts))
