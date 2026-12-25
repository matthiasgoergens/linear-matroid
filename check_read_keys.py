"""Exercise the two-key decoder on unequal brackets with coarse bins.

The bin widths here deliberately allow collisions. These are structural
checks of necessary events, without a probability or runtime claim.
"""
from bisect import bisect_left
from collections import Counter
from random import Random

from check_block_anchor import scan


def test():
    rng = Random(953831)
    counts = Counter()
    for _ in range(2500):
        n, a = 13, 4
        keys = range(n)
        cols = [rng.getrandbits(rng.choice((2, 4, 5))) for _ in keys]
        value = rng.sample(range(256), n)
        anchors = sorted(range(a), key=value.__getitem__)
        bounds = [value[i] for i in anchors]
        points = set(anchors)
        groups = {}
        gap = {}
        for i in range(a, n):
            ends = [j for j in range(a) if rng.randrange(2)]
            groups[i] = ends
            gap[i] = bisect_left(bounds, value[i])
            slot = bisect_left(ends, gap[i])
            lo, hi = ([-1]+ends)[slot]+1, (ends+[a])[slot]
            if lo == hi and rng.randrange(3) == 0:
                points.add(i)

        def placement(i, right):
            if i < a:
                return 2*anchors.index(i)+1, 0, 0
            if i in points:
                return 2*gap[i], 0, value[i]
            ends = groups[i]
            slot = bisect_left(ends, gap[i])
            if right:
                return 2*(ends+[a])[slot], 1, i
            return 2*(([-1]+ends)[slot]+1), -1, i

        for right in (False, True):
            slots = {i: placement(i, right) for i in keys}
            basis = scan(cols, sorted(keys, key=slots.get))
            dest = Counter()
            for i in set(keys)-points:
                other = slots | {i: placement(i, not right)}
                if (i in basis) == (i in scan(cols, sorted(keys, key=other.get))):
                    continue
                assert (i in basis) != right
                candidates = basis if right else set(keys)-basis
                # Replace y by i on right charges and i by y on left charges.
                valid = [y for y in candidates if len(scan(
                    cols, (basis-{y}) | {i} if right else (basis-{i}) | {y}
                )) == len(basis)]
                y = (max if right else min)(valid, key=slots.get)
                dest[y] += 1
                counts['arrows'] += 1
                if y < a:
                    cat = 2*anchors.index(y)+1
                    counts['anchor'] += 1
                else:
                    ends = groups[y]
                    bins = [bounds[j]//8 for j in ends]
                    if value[y]//8 in bins:
                        counts['collision'] += 1
                        continue
                    k = bisect_left(bins, value[y]//8)
                    cat = 2*((ends+[a])[k] if right else ([-1]+ends)[k]+1)
                assert cat == slots[y][0]
                edges = [2*j+1 for j in groups[i]]
                assert cat not in edges
                assert bisect_left(edges, cat) == bisect_left(edges, 2*gap[i])
            counts['reused'] += sum(c > 1 for c in dest.values())
    assert all(counts[k] > 0 for k in ('arrows', 'anchor', 'collision', 'reused'))
    print(dict(counts))


if __name__ == '__main__':
    test()
