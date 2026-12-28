"""Exhaust all compatible winner subsets and all legal orders on small instances."""
from collections import Counter
from itertools import combinations, permutations
from random import Random

from check_packet_splice import distance, greedy


def trial(rng, n):
    # Labels are in real order. Give every gap its own odd key.
    labels = range(n)
    dim = rng.randint(1, n)
    columns = [rng.getrandbits(dim) for _ in labels]
    pred = []
    density = rng.choice([.08, .25, .5])
    for y in labels:
        parents = {x for x in range(y) if rng.random() < density}
        pred.append(set(parents).union(*(pred[x] for x in parents)))
    packets = [[] for _ in range(rng.randint(1, 3))]
    for x in labels:
        rng.choice(packets).append(x)
    packets = [row for row in packets if row]
    chunks = []
    for row in packets:
        parts = []
        for x in row:
            if not parts or rng.randrange(2):
                parts.append(set())
            parts[-1].add(x)
        chunks.append(parts)
    return check(rng, columns, pred, chunks)


def check(rng, columns, pred, chunks, ids=None):
    labels = range(len(columns))
    w = [2*(x+1) for x in labels]
    packets = [set.union(*parts) for parts in chunks]
    start = {x: w[max(parts[i-1])]+1 if i else 0
             for parts in chunks for i, part in enumerate(parts) for x in part}
    t = [max(start[x] for x in pred[y] | {y}) for y in labels]

    # Enumerate R extensions and draw the public tie order from them.
    legal = []
    e = 0
    for order in permutations(labels):
        if any(order.index(x) > order.index(y) for y in labels for x in pred[y]):
            continue
        legal.append(order)
        winners = greedy(columns, order)
        e = max(e, sum(distance(order, winners, row) for row in packets))
    if ids is None:
        ids = rng.choice(legal)
    assert ids in legal
    proxy = tuple(sorted(ids, key=t.__getitem__))
    assert proxy in legal
    D = greedy(columns, proxy) - greedy(columns, labels)
    conflicts = {(x, y) for y in D for x in D & pred[y] if w[x] > t[y]}
    stats = Counter(instances=1, extensions=len(legal), changes=bool(D),
                    conflicts=bool(conflicts))
    for k in range(len(D)+1):
        for subset in combinations(D, k):
            A = set(subset)
            charge = sum(max(len(part & A) for part in parts) for parts in chunks)
            if any(x in A and y in A for x, y in conflicts):
                stats['excluded'] += 1
                stats['would violate'] += k > 2*e + charge
                continue
            # Freeze all nonmembers of A once. Test all independent moves.
            lifted = [max([t[y]] + [w[x] for x in A & (pred[y] | {y})])
                      for y in labels]
            for j in range(k+1):
                for subset_keep in combinations(subset, j):
                    keep = set(subset_keep)
                    times = [t[x] if x in keep else lifted[x] for x in labels]
                    order = tuple(sorted(ids, key=times.__getitem__))
                    assert order in legal
                    assert greedy(columns, order) & A == keep
                    stats['cube corners'] += 1
            assert k <= 2*e + charge
            stats['checked'] += 1
            stats['nonempty'] += k > 0
            stats['charge below size'] += charge < k
            stats['tight with positive e'] += k == 2*e + charge and e > 0
    return stats


if __name__ == '__main__':
    rng = Random(71371)
    total = Counter()
    for _ in range(1000):
        total.update(trial(rng, rng.randint(4, 7)))
    # Three parallel pairs 0/1, 3/4, 6/7. Coloops 2 and 5 delay 3 and 6.
    # Every row except [1,4,7] is always a prefix. That row needs at most
    # one edit, yet all three proxy winners are new and in separate chunks.
    example = check(rng, [1, 1, 8, 2, 2, 16, 4, 4],
                    [set(), set(), set(), {2}, set(), set(), {5}, set()],
                    [[{1}, {4}, {7}], [{0}], [{2}, {3}], [{5}, {6}]],
                    (1, 0, 2, 3, 4, 5, 6, 7))
    assert example['tight with positive e']
    total.update(example)
    assert total['excluded'] and total['charge below size']
    print(dict(total))
