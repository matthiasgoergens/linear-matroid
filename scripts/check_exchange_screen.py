"""Exhaustively compare rank deficits of screens with direct greedy correction."""
from collections import Counter
from itertools import accumulate, combinations, permutations, product

from check_face_flow import families


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & mask


def k4():
    """Trees are exactly the triples incident to all four vertices."""
    edges = list(combinations(range(4), 2))
    return {sum(1 << i for i in triple) for triple in combinations(range(6), 3)
            if len({v for i in triple for v in edges[i]}) == 4}


def check(n, matroids):
    bits = tuple(1 << i for i in range(n))
    full = (1 << n) - 1
    orders = [(p, tuple(accumulate(p))) for p in permutations(bits)]
    stats = Counter()
    minima = Counter()

    def labels(s):
        return tuple(i for i in bits if i & s)

    for bases in matroids:
        stats['matroids'] += 1
        rank = [max((b & s).bit_count() for b in bases) for s in range(full+1)]
        for d, c in product(bases, repeat=2):
            left, right = c & ~d, d & ~c
            pairs = list(product(labels(left), labels(right)))
            best = len(pairs) + 1
            graphs = range(1 << len(pairs))
            endpoints = [0] * len(graphs)
            for g in graphs[1:]:
                x, y = pairs[(g & -g).bit_length()-1]
                endpoints[g] = endpoints[g & (g-1)] | x | y

            def solve(p, active):
                # Contract the inactive incumbents and delete other inactive labels.
                ans = d & ~active
                for x in p:
                    if x & active and rank[ans | x] > rank[ans]:
                        ans |= x
                assert ans in bases
                return ans

            def violations(p):
                return sum(1 << i for i, (x, y) in enumerate(pairs)
                           if p.index(x) < p.index(y))

            def deficits(p, cuts):
                result = {}
                for active in set(endpoints):
                    ans = solve(p, active)
                    result[active] = max((c & s).bit_count() - (ans & s).bit_count()
                                         for s in cuts)
                return violations(p), result

            options = [deficits(p, cuts) for p, cuts in orders]
            for g in graphs:
                stats['graphs'] += 1
                adj = {x: 0 for x in bits}
                for i, (x, y) in enumerate(pairs):
                    if g >> i & 1:
                        adj[x] |= y
                        adj[y] |= x

                def neighbours(s):
                    out = 0
                    for a in labels(s):
                        out |= adj[a]
                    return out

                predicted = 0
                for u in subsets(left):
                    nu = neighbours(u)
                    for v in subsets(right & ~nu):
                        nv = neighbours(v)
                        contracted = c & ~(nv | u)
                        gain = rank[contracted | nu | v] - contracted.bit_count()
                        gap = (u | v).bit_count() - gain
                        predicted = max(predicted, gap)
                        stats['anticomplete'] += 1
                        if gap <= 0:
                            continue

                        # The only violations are between X and Y.
                        x, y = left & ~nv, right & ~nu
                        cut = (d & ~y) | x
                        p = labels(d & ~y) + labels(x) + labels(y) + labels(full & ~(d | x))
                        active = endpoints[g & violations(p)]
                        assert not active & (u | v)
                        ans = solve(p, active)
                        assert (c & cut).bit_count() - (ans & cut).bit_count() >= gap
                        stats['witnesses'] += 1

                actual = max(loss[endpoints[g & wrong]] for wrong, loss in options)
                assert actual == predicted, (bases, d, c, g, actual, predicted)
                stats['orders'] += len(orders)
                if not actual:
                    best = min(best, g.bit_count())
                    stats['valid'] += 1

            assert left.bit_count() <= best <= len(pairs)
            minima[left.bit_count(), best] += 1

    print(n, 'labels', dict(stats), 'counts by (distance, minimum edges)', dict(minima))
    return stats, minima


if __name__ == '__main__':
    four = (b for r in range(5) for b in families((1, 2, 4, 8), range(16), r))
    stats, _ = check(4, four)
    assert stats['matroids'] == 68
    _, minima = check(6, [k4()])
    assert minima[3, 5] == 12
