"""Check robust advance batches on small binary matroids, including loops.

Labels are in true cheap-first order. The proposed basis W can be
incompatible with the learned partial order.
"""
from collections import Counter
from random import Random

from check_packet_splice import greedy


def subsets(labels):
    labels = sorted(labels)
    for bits in range(1 << len(labels)):
        yield {x for i, x in enumerate(labels) if bits >> i & 1}


def trial(rng, n):
    E = set(range(n))
    dim = rng.randint(1, n)
    cols = [rng.randrange(1 << dim) for _ in range(n)]
    G = greedy(cols, range(n))
    W = greedy(cols, rng.sample(range(n), n))
    pred = []
    for y in range(n):
        parents = {x for x in range(y) if rng.random() < .35}
        pred.append(parents.union(*(pred[x] for x in parents)))
    swaps = {(y, z) for y in W for z in E-W
             if len(greedy(cols, W-{y} | {z})) == len(W)}
    bad = {(x, y, z) for y, z in swaps for x in pred[y] if x >= z}
    stats = Counter(instances=1, triples=len(bad),
                    diagonal=sum(x == z for x, y, z in bad))

    for A in subsets(E):
        u = sorted(E, key=lambda x: (max((pred[x] | {x}) - A, default=-1), x))
        pos = {x: i for i, x in enumerate(u)}
        gap = {y: max((pos[x] for x in pred[y]), default=-1) for y in W}

        def key(x, moved):
            return (gap[x] if x in moved else pos[x], pos[x])

        U = greedy(cols, u)
        V = greedy(cols, sorted(E, key=lambda x: key(x, W)))
        gains = V-U
        assert (W-G)-A <= W-U
        for S in subsets(W):
            scores = {x: key(x, S) for x in E}
            assert all(scores[x] < scores[y] for y in E for x in pred[y])
            assert greedy(cols, sorted(E, key=scores.get)) & gains == S & gains
            stats['mixes'] += 1

        for B in [set(), {y for y in W if rng.getrandbits(1)}]:
            K = {z for x, y, z in bad if x not in A and y not in B}
            Q = (A-W) | K
            assert all(key(y, W) < key(z, W) for y, z in swaps
                       if y not in B and z not in Q)
            bill = len(greedy(cols, B | Q))
            assert len(W-V) <= bill
            assert len((W-G)-A-gains) <= bill

            # Contract marked basis labels and delete marked outsiders.
            # Recompute all residual exchanges by testing independence
            # with the contracted columns included.
            C = (A | B) & W
            live = E-C-Q
            for y in W-C:
                for z in live-W:
                    test = C | ((W-C)-{y}) | {z}
                    if greedy(cols, test) == test:
                        assert all(x < z for x in pred[y] & live)
            stats['covers'] += 1
    return stats


if __name__ == '__main__':
    rng = Random(20261229)
    counts = Counter()
    for size in range(1, 9):
        for _ in range(24):
            counts.update(trial(rng, size))
    print(dict(counts))
