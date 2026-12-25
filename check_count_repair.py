"""Finite checks for repairing aggregate counts using an ordered clone matroid."""
from collections import Counter
from itertools import product
from random import Random

from check_batch_repair import scan
from check_joint_forest import family, recover_bases
from check_packet_greedy import subsets


def initial(counts):
    return {(x, j) for x, count in enumerate(counts) for j in range(count)}


def multiplicities(rows, n):
    return tuple(sum(x in row for row in rows) for x in range(n))


def trial(ranks, weights, stats, rng=None):
    n = len(weights)
    ids = frozenset(range(n))
    order = sorted(ids, key=lambda x: (weights[x], x))
    f = {s: sum(rank(s) for rank in ranks) for s in subsets(ids)}
    cap = tuple(f[frozenset({x})] for x in range(n))
    clones = initial(cap)
    # Precompute which copies lie above each label set; rank queries then
    # use the defining minimum, independently of the greedy increments.
    cover = [(r, frozenset(c for c in clones if c[0] in s)) for s, r in f.items()]

    def clone_rank(y):
        return min(r + len(y-covered) for r, covered in cover)

    if rng is None:
        table = {s: clone_rank(s) for s in subsets(clones)}
        assert table[frozenset()] == 0
        for s, value in table.items():
            for x in clones-s:
                delta = table[s | {x}]-value
                assert delta in (0, 1)
                for y in clones-s-{x}:
                    assert table[s | {x, y}]-table[s | {y}] <= delta
            stats['rank subsets'] += 1

    for s, value in f.items():
        assert clone_rank({c for c in clones if c[0] in s}) == value
    seq = sorted(clones, key=lambda c: (weights[c[0]], *c))
    answer = scan(clone_rank, set(), seq)
    before = frozenset()
    increments = [0]*n
    for x in order:
        increments[x] = f[before | {x}]-f[before]
        before |= {x}
    assert answer == initial(increments)
    truth = tuple(frozenset(scan(rank, set(), order)) for rank in ranks)
    assert tuple(increments) == multiplicities(truth, n)
    if n <= 5:
        assert recover_bases(ids, ranks, Counter(x for x, _ in answer), stats) == truth
        stats['lifts'] += 1

    def check(counts):
        error = sum(abs(a-b) for a, b in zip(counts, increments))
        assert len(initial(counts) ^ answer) == error
        stats['predictions'] += 1
        return error

    if rng is None:
        # Every clipped count prediction, including nonbasis predictions.
        for counts in product(*(range(c+1) for c in cap)):
            check(counts)
        # Predictions from independently chosen bases need not arise from
        # a common order; errors can cancel at one or more labels.
        rows = [[s for s in f if rank(s) == len(s) == rank(ids)] for rank in ranks]
        for guess in product(*rows):
            error = check(multiplicities(guess, n))
            raw = sum(len(a ^ b) for a, b in zip(guess, truth))
            assert error <= raw
            if error == 0:
                assert guess == truth
            stats['strict cancellation'] += error < raw
    else:
        for _ in range(30):
            check([rng.randrange(c+1) for c in cap])
    stats['trials'] += 1
    stats['tied'] += len(set(weights)) < n


if __name__ == '__main__':
    counts = Counter()
    # Every pair of rank-at-most-one supports, every weak order on three
    # labels (some repeated), all counts, and all tuples of candidate bases.
    for supports in product(subsets(range(3)), repeat=2):
        ranks = tuple(lambda s, a=a: int(bool(a & s)) for a in supports)
        for weights in product(range(3), repeat=3):
            trial(ranks, weights, counts)
    rng = Random(91527)
    for n in (5, 8):
        for _ in range(100):
            ranks = tuple(family(n, rng))
            weights = rng.choices(range(n//2), k=n) if rng.randrange(2) else rng.sample(range(n), n)
            trial(ranks, weights, counts, rng)
            counts['Vámos trials'] += n == 8
    assert counts['strict cancellation']
    print(dict(counts))
