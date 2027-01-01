"""Check dispersed row error for random binary slot systems and all key orders."""
from itertools import permutations
from random import Random


def rank(columns):
    pivots = {}
    for v in columns:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def check(rng):
    group = [0, 0, 0, 1, 1, 2]
    labels = range(len(group))
    # Direct sum via disjoint coordinates. Each row has its own binary matrix.
    columns = [rng.randrange(8) << (3 * rng.randrange(3)) for _ in labels]
    cuts = [[x for x in labels if mask >> group[x] & 1] for mask in range(8)]
    caps = [rank(columns[x] for x in cut) for cut in cuts]
    # Two layers. Randomly reassign the second layer's slots within groups.
    slot = list(labels)
    for g in range(3):
        ids = [x for x in labels if group[x] == g]
        for x, y in zip(ids, rng.sample(ids, len(ids))):
            slot[x] = y
    layers = [columns, [columns[i] for i in slot]]
    tight = 0
    for order in permutations(labels):
        winners = set()
        for x in order:
            trial = winners | {x}
            if all(len(trial.intersection(c)) <= r for c, r in zip(cuts, caps)):
                winners = trial
        assert len(winners) == caps[-1]
        k = 0
        for g in range(3):
            count = sum(group[x] == g for x in winners)
            k += min(count, group.count(g) - count)
        error = 0
        for layer in layers:
            local = set()
            for x in order:
                if rank(layer[i] for i in local | {x}) > len(local):
                    local.add(x)
            error += len(local ^ winners)
        assert error <= 4*k, (columns, slot, order, error, k)
        tight += int(error == 4*k and k > 0)
    return tight


if __name__ == "__main__":
    rng = Random(171695)
    print("72,000 cases, positive equality cases:", sum(check(rng) for _ in range(100)))
