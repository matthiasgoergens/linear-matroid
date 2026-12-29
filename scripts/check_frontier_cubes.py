"""Check terminal cube rearrangements and rank loss with moved guards."""
from collections import Counter
from itertools import combinations
from random import Random


def reduce_vector(space, v):
    while v and v.bit_length() in space:
        v ^= space[v.bit_length()]
    return v


def span(cols, labels):
    space = {}
    for x in labels:
        v = reduce_vector(space, cols[x])
        if v:
            space[v.bit_length()] = v
    return space


def rank(cols, labels):
    return len(span(cols, labels))


def recover(cols, prefix, pairs, target):
    """Exhaust all internal contractions until enough original pairs lift."""
    labels = [x for p in pairs for x in p]
    for size in range(len(labels) + 1):
        for contracted in combinations(labels, size):
            space = span(cols, prefix + list(contracted))
            good = [x for x, y in pairs if not reduce_vector(space, cols[x] ^ cols[y])]
            if rank(cols, prefix + list(contracted) + good) >= target + len(space):
                return size
    raise AssertionError((prefix, pairs, target))


def trial(rng, d):
    indices = range(1 << d)
    axis = 1 << rng.randrange(d)
    cols = {}
    for i in indices:
        cols[2*i] = cols[2*i+1] = 1 << i
        for b in range(d):
            if (1 << b) & i:
                cols[2*i+1] ^= 1 << (i ^ (1 << b))
    start = [2*i for i in indices if i & axis]
    end = [2*i+1 for i in indices if not i & axis]
    pairs = [(2*i, 2*(i | axis)+1) for i in indices if not i & axis]
    bins = [[] for _ in range(rng.randrange(1, 5))]
    for pair in pairs:
        rng.choice(bins).append(pair)
    early, late = [], []
    for i in indices:
        if rng.random() < .18:
            rng.choice([early, late]).extend([2*i, 2*i+1])
    guards = set(early + late)
    def live(xs):
        return [x for x in xs if x not in guards]

    middle = [x for group in bins for p in group for x in p]
    order = early + live(start + middle + end) + late
    queries = []
    marks = set()
    for _ in range(rng.randrange(7)):
        items = rng.choices(order, k=rng.randrange(2, 3*len(order)))
        reverse = rng.choice([False, True])
        k = rng.randrange(1, len(items))
        actual = sorted(items, key=order.index, reverse=reverse)
        queries.append((items, reverse, k, Counter(actual[:k])))
        for group in bins:
            hit = [p for p in group if set(live(p)).intersection(items)]
            touched = set(live([x for p in hit for x in p]))
            if any(x != y for x in touched.intersection(actual[:k])
                   for y in touched.intersection(actual[k:])):
                marks.update(hit)

    reference, moved = start.copy(), early + live(start)
    loss = changed = contracts = 0
    for group in bins:
        kept = [p for p in group if p not in marks and guards.isdisjoint(p)]
        rest = [x for p in group if p not in kept for x in p]
        reference += rest
        moved += live(rest)
        common = live(reference)
        assert common == live(moved)
        block = [x for p in kept for x in p]
        def increment(prefix):
            return rank(cols, prefix + block) - rank(cols, prefix)
        assert increment(reference) == len(kept)
        assert all(increment(reference + list(p)) == len(kept)-1 for p in kept)
        cost = 2*increment(common) - increment(moved) - increment(reference)
        assert cost >= 0
        loss += cost
        changed += cost > 0
        contracts += recover(cols, moved, kept, len(kept) - 2*cost)
        rng.shuffle(block)
        reference += block
        moved += block
    assert loss <= 2*len(guards)
    moved += live(end) + late
    assert all(moved.index(2*i) < moved.index(2*i+1) for i in indices)
    for items, reverse, k, expected in queries:
        assert Counter(sorted(items, key=moved.index, reverse=reverse)[:k]) == expected
    return changed, contracts


if __name__ == '__main__':
    rng = Random(417)
    results = [trial(rng, rng.randrange(2, 5)) for _ in range(1500)]
    print('trials', len(results), 'positive loss bins', sum(x for x, _ in results),
          'contractions used', sum(x for _, x in results))
