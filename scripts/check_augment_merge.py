"""Exhaust every cheapest augmentation for one unit of virtual merge demand."""
from collections import Counter
from itertools import combinations, product

from check_face_flow import families


def maximum_matchings(free):
    """Brute force all maximum free matchings as right-to-left maps."""
    for size in range(len(free), -1, -1):
        found = False
        for edges in combinations(free, size):
            matched = {y: x for x, y in edges}
            if len(matched) == len(set(matched.values())) == size:
                found = True
                yield matched
        if found:
            return


def augmentations(left, right, cost, matched):
    """Enumerate simple augmenting paths, retaining their forward edges."""
    def extend(x, seen):
        for y in right:
            if y in seen or (x, y) not in cost:
                continue
            if y not in matched:
                yield ((x, y),)
            else:
                for tail in extend(matched[y], seen | {y}):
                    yield ((x, y),) + tail

    for x in left:
        if x not in matched.values():
            yield from extend(x, set())


def check():
    bits = (1, 2, 4, 8)
    sets = range(16)
    # Every order admits a topological labelling in this direction.
    pairs = list(combinations(bits, 2))
    posets = set()
    for mask in range(1 << len(pairs)):
        arcs = [e for j, e in enumerate(pairs) if mask >> j & 1]
        posets.add(tuple(s for s in sets if all(s & a or not s & b for a, b in arcs)))
    count = [[(b & s).bit_count() for s in sets] for b in sets]
    stats = Counter()
    for r in range(5):
        for bases in families(bits, sets, r):
            stats['matroids'] += 1
            rank = [max(count[b][s] for b in bases) for s in sets]
            for ideals in posets:
                virtual = {b for b in sets if b.bit_count() == r
                           and all(count[b][s] <= rank[s] for s in ideals)}
                for d, c in product(virtual, repeat=2):
                    t = max(count[c][s] - count[d][s] for s in ideals) - 1
                    if t < 0:
                        continue
                    stats['instances'] += 1
                    direct = min((e & ~d).bit_count() for e in virtual
                                 if all(count[e][s]+t >= count[c][s] for s in ideals))
                    left = [x for x in bits if x & c & ~d]
                    right = [y for y in bits if y & d & ~c]
                    cost = {}
                    for x, y in product(left, right):
                        if all(not s & x or s & y for s in ideals):
                            cost[x, y] = 0
                        elif (d ^ x ^ y) in virtual:
                            cost[x, y] = 1
                    free = [edge for edge in cost if not cost[edge]]
                    for matched in maximum_matchings(free):
                        stats['matchings'] += 1
                        case = bases, ideals, d, c, t, matched
                        assert len(matched) == len(left) - t - 1, case
                        paths = list(augmentations(left, right, cost, matched))
                        assert paths, case
                        prices = [sum(cost[e] for e in path) for path in paths]
                        assert min(prices) == direct, case
                        for path, price in zip(paths, prices):
                            if price != direct:
                                continue
                            stats['paths'] += 1
                            stats['multi_charge_paths'] += int(price > 1)
                            charged = [e for e in path if cost[e]]
                            assert all((x, y) not in cost for i, (x, _) in enumerate(charged)
                                       for _, y in charged[i+1:]), (case, path)
                            for mask in range(1 << price):
                                stats['subsets'] += 1
                                e = d
                                outcomes = []
                                for i, (x, y) in enumerate(charged):
                                    if mask >> i & 1:
                                        e ^= x ^ y
                                        outcomes.append((x, y))
                                    else:
                                        outcomes.append((y, x))
                                assert e in virtual, (case, path, mask)
                                # Each surviving ideal must respect the chosen winners.
                                for s in ideals:
                                    if all(not s & loser or s & winner
                                           for winner, loser in outcomes):
                                        assert count[e][s] >= max(count[d][s], count[c][s]-t), (
                                            case, path, mask, s)
    print(len(posets), 'topologically labelled posets', dict(stats))


if __name__ == '__main__':
    check()
