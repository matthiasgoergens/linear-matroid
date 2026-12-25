"""Check the batch cap, count decoder and unsorted anchor bound."""
from itertools import permutations, combinations
from math import comb
from random import Random
from check_range_cube import greedy


def trial(rng, n, density):
    labels = range(n)
    pred = [set() for _ in labels]
    for y in labels:
        for x in range(y):
            if rng.random() < density:
                pred[y].update(pred[x] | {x})
    d = tuple(labels)
    cols = [rng.randrange(1, 1 << (n//2)) for _ in labels]
    orders = [a for a in permutations(labels)
              if all(a[x] < a[y] for y in labels for x in pred[y])]
    bases = {a: greedy(sorted(labels, key=a.__getitem__), cols) for a in orders}
    sets = [frozenset(x for x in labels if s >> x & 1)
            for s in range(1 << n) if greedy([x for x in labels if s >> x & 1], cols) == s
            and s.bit_count() == bases[d].bit_count()]
    vcd = max(s.bit_count() for s in range(1 << n)
              if len({s & b for b in bases.values()}) == 1 << s.bit_count())
    cap = pairs = cases = errors = 0
    for a in orders:
        last = [max((a[x] for x in pred[y]), default=-1) for y in labels]
        first = sorted(labels, key=lambda y: (2*a[y] if bases[a] >> y & 1
                                               else 2*last[y]+1, d[y]))
        gain = (greedy(first, cols) & ~bases[a]).bit_count()
        # A new order is reachable iff each y follows all old labels
        # through its last predecessor. Check every candidate extension.
        reachable = [b for b in orders if all(b[x] < b[y] for y in labels
                                                for x in labels if a[x] <= last[y])]
        assert gain == max((bases[b] & ~bases[a]).bit_count() for b in reachable)
        pairs += len(reachable)
        cap = max(cap, gain)
    assert cap <= vcd
    for a in orders:
        starts = [a]
        for _ in range(n):
            starts.append([max((starts[-1][x] for x in pred[y]), default=-1)
                           for y in labels])
        for m in range(n+1):
            bill = 0
            for sample in combinations(labels, m):
                cases += 1
                key = [max((x for x in sample if x == y or x in pred[y]),
                           default=-1, key=a.__getitem__) for y in labels]
                slots = [a[x] if x != -1 else -1 for x in key]
                rounded = sorted(labels, key=lambda y: (slots[y], d[y]))
                H = greedy(rounded, cols)
                def counts(B):
                    return tuple(sum(key[x] == i for x in B) for i in (-1,)+sample)
                true = frozenset(x for x in labels if H >> x & 1)
                target = counts(true)
                # Decode the basis without using the order of the keys.
                tied = [B for B in sets if counts(B) == target]
                assert [B for B in tied if sum(B) <= sum(true)] == [true]
                error = (H & ~bases[a]).bit_count()
                errors += error
                bill += error
                for k, row in enumerate(starts):
                    assert error <= k*cap + sum(row[x] > slots[x] for x in labels)
            for k in range(n):
                assert bill <= k*cap*comb(n, m) + n*comb(n-k-1, m)
    return pairs, cases, errors, int(cap < vcd)


if __name__ == '__main__':
    rng = Random(237)
    results = [trial(rng, 5, rng.uniform(.1, .8)) for _ in range(64)]
    assert all(sum(row[i] for row in results) > 0 for i in range(3))
    print('batch endpoints, samples, misses, strict VC gaps:', tuple(map(sum, zip(*results))))
