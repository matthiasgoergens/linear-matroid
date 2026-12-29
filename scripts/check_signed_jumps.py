"""Exhaust all labelled four-key posets consistent with the hidden order
and all coverage functions counting hits on an unordered pair of nonempty
sets (possibly equal). Every sample is tested, including both extremes.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement

from check_drop_merge import bits, dependencies, greedy, heights, subsets


def posets(order):
    pairs = tuple(combinations(order, 2))
    for mask in range(1 << len(pairs)):
        down = {x: x for x in order}
        for i, (x, y) in enumerate(pairs):
            if mask >> i & 1:
                down[y] |= x
        if all(down[x] & ~down[y] == 0 for y in order for x in bits(down[y])):
            yield down


def check(f, down, d, stats):
    order = tuple(down)
    full = sum(order)
    exact = greedy(f, order)
    missing = {}
    total = 0
    for sample in subsets(full):
        # Disjoint packets assigned to the earliest sampled successor.
        packets = {}
        covered = 0
        for x in bits(sample):
            packets[x] = down[x] & ~covered
            covered |= down[x]
        total += covered.bit_count()
        assert all(packets[x] & x for x in packets)
        unions = {s: sum(packets[x] for x in bits(s)) for s in subsets(sample)}
        g = {s: f[a] for s, a in unions.items()}
        ans = greedy(g, bits(sample))
        req = dependencies(g, sample, 0, ans)
        # Complement of upward closure is the largest ideal avoiding y.
        bases = {}
        for y in unions:
            ideal = sum(x for x in packets if not req[x] & y)
            assert g[ideal] == sum(ans[x] for x in bits(ideal))
            bases[y] = unions[ideal]

        late = sample
        for x in order:
            earlier = unions[sample ^ late]
            assert bases[late] == earlier
            missing[sample, x] = down[x] & ~earlier
            if sample & x:
                assert missing[sample, x] == packets[x]
            values = []
            for t in (down[x] ^ x, down[x]):
                gain = {y: f[a | t] - f[a] for y, a in bases.items()}
                assert all(gain[y] <= gain[y | z] for y in gain for z in bits(sample ^ y))
                assert all(gain[y] + gain[z] >= gain[y & z] + gain[y | z]
                           for y in gain for z in gain)
                jumps = {0: 0}
                for y in sorted(subsets(late))[1:]:
                    jumps[y] = max(jumps[y ^ z] + (gain[y] > gain[y ^ z]) for z in bits(y))
                assert jumps[late] <= (d + 1) * (t & ~earlier).bit_count()
                values.append(gain[late])
                stats['rows'] += 1
            a = earlier | (down[x] ^ x)
            assert values[1] - values[0] == f[a | x] - f[a] >= exact[x]
            stats['strict_upper'] += values[1] - values[0] > exact[x]
            late &= ~x
        stats['samples'] += 1

    assert all(packet == missing[s ^ x, x] for (s, x), packet in missing.items())
    assert sum(packet.bit_count() for packet in missing.values()) == 2 * total
    stats['instances'] += 1


if __name__ == '__main__':
    stats = Counter()
    for a, b in combinations_with_replacement(range(1, 16), 2):
        f = [bool(s & a) + bool(s & b) for s in range(16)]
        d = max(heights(f, 15).values())
        for down in posets(tuple(bits(15))):
            check(f, down, d, stats)
    assert stats['strict_upper']
    print(dict(stats))
