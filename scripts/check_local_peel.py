"""Finite check of the largest-interval-first chain sweep.

Labels are numbered in increasing weight order. Each bit mask names a set
of labels. We take every possible transitive closure on six labels in this
order, then also sample larger posets with independent random layouts.
"""
from itertools import combinations
from random import Random


def closure(n, pairs):
    below = [0] * n
    for x, y in pairs:
        below[y] |= 1 << x
    for y in range(n):
        for x in range(y):
            if below[y] >> x & 1:
                below[y] |= below[x]
    return tuple(below)


def posets(n):
    edges = list(combinations(range(n), 2))
    return sorted({closure(n, (e for i, e in enumerate(edges) if mask >> i & 1))
                   for mask in range(1 << len(edges))})


def all_chains(below):
    chains = [0]
    for y, predecessors in enumerate(below):
        # Appending the new greatest label requires every old one below it.
        chains.extend([s | (1 << y) for s in chains if not s & ~predecessors])
    return chains[1:]


def check(below, layout, rng):
    n = len(layout)
    chains = all_chains(below)
    rng.shuffle(chains)  # The first admissible chain need not be longest.
    intervals = []
    for length in range(n, 0, -1):
        for start in range(n - length + 1):
            stop = start + length
            mask = sum(1 << x for x in layout[start:stop])
            padded = sum(1 << x for x in layout[max(0, start-length):stop+length])
            intervals.append((length, mask, padded, [s for s in chains if not s & ~mask]))

    tests = 0
    for d in range(1, n+1):
        free = (1 << n) - 1
        assigned = {}
        cost = 0
        for length, mask, padded, candidates in intervals:
            threshold = (length + d - 1) // d
            # The free set only shrinks, so one scan exhausts this interval.
            for s in candidates:
                if s.bit_count() >= threshold and not s & ~free:
                    free ^= s
                    cost += padded.bit_count()
                    for x in range(n):
                        if s >> x & 1:
                            assert x not in assigned
                            assigned[x] = (length, mask, padded)
        assert not free and cost <= 3*d*n

        for length, mask, _, candidates in intervals:
            good = 0
            for x in range(n):
                if mask >> x & 1:
                    size, original, expanded = assigned[x]
                    assert original & mask
                    if size >= length:
                        assert not mask & ~expanded
                        good |= 1 << x
            for s in candidates:
                assert d * (s & ~good).bit_count() < length
                tests += 1
    return tests


if __name__ == '__main__':
    rng = Random(63813)
    small = posets(6)
    tests = sum(check(p, rng.sample(range(6), 6), rng) for p in small)
    for i in range(100):
        n = 9
        p = closure(n, (e for e in combinations(range(n), 2) if rng.randrange(10) < i % 10))
        tests += check(p, rng.sample(range(n), n), rng)
    print(f'{len(small)} six-label posets, 100 larger samples, {tests} interval-chain checks')

    from local_peel import sweep, local_chain
    from chain_join import prepare
    for n in (1, 8, 22, 56):
        for d in (1, 2, 5, 13):
            w = rng.sample(range(n), n)
            calls = []
            def lt(a, b):
                calls.append((a, b))
                return w[a] < w[b]
            _, pred, initial = prepare(n, lt, cutoff=1, root_parts=1)
            stamp, rank, events, bill = sweep(pred, lt, d)
            assert bill == len(calls)-initial
            assert sorted(x for _, _, path in events for x in path) == list(range(n))
            assert sum(s for l, s, path in events) <= d*n
            reach = [0]*n
            for a, b in calls:
                if w[a] > w[b]:
                    a, b = b, a
                reach[b] |= 1 << a
            for b in sorted(range(n), key=w.__getitem__):
                for a in range(n):
                    if reach[b] >> a & 1:
                        reach[b] |= reach[a]
            assert all(p & ~r == 0 for p, r in zip(pred, reach))
            for s in range(1, n+1):
                for l in range(n-s+1):
                    c = local_chain(stamp, rank, l, s)
                    assert all(reach[b] >> a & 1 for a, b in zip(c, c[1:]))
    print("Verified interval lists against oracle transcripts")

    def nested_greedy(r, order):
        owner = {}
        def extend(slot, seen):
            for j in range(r):
                if j <= slot < 2*r-j and j not in seen:
                    seen.add(j)
                    if j not in owner or extend(owner[j], seen):
                        owner[j] = slot
                        return True
            return False
        return {slot for slot in order if extend(slot, set())}

    for m in range(2, 10):
        r = m*m
        for width in (1, m):
            for right_first in (False, True):
                order = []
                for i in range(0, r, width):
                    left = list(reversed(range(i, i+width)))
                    right = [2*r-1-x for x in left]
                    order.extend(right+left if right_first else left+right)
                answer = set(range(r, 2*r) if right_first else range(r))
                assert nested_greedy(r, order) == answer
        wrong = [x for j in reversed(range(r)) for x in (j, 2*r-1-j)]
        assert nested_greedy(r, wrong) != set(range(r))
    print('Verified outer-first nested schedules and detected inner-first error')
