"""Independent small cases of the dyadic comparison price example."""
from itertools import combinations


def greedy(columns, order):
    pivots = {}
    chosen = set()
    for label in order:
        col = columns[label]
        while col:
            bit = col.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = col
                chosen.add(label)
                break
            col ^= pivots[bit]
    return chosen


def check(h):
    size = 1 << h
    columns = [1]
    for i in range(1, size + 1):
        x = 1 << i
        y = x | 1
        gap = 1
        while gap < i:
            y |= 1 << (i - gap)
            gap *= 2
        columns.extend([x, y])
    assert len(set(columns)) == len(columns)
    scales = [0] + [1 << j for j in range(h)]
    bases, flipped, prices = {}, {}, {}
    for s in scales:
        order = [0]
        for i in range(size):
            x = 1 + 2 * (i ^ s)
            order.extend([x, x + 1])
        bases[s] = greedy(columns, order)
        assert bases[s] == {0} | {
            j for i in range(size) if not s or i & s
            for j in ([1 + 2*i, 2 + 2*i] if s else [1 + 2*i])
        }
        flipped[s] = {(b, a) for a, b in combinations(order, 2) if b < a}
        if s:
            assert len(flipped[s]) == 2 * size * s
            # Window batch lower bound permits swapping an arbitrary subset.
            blocks = size // (2 * s)
            if blocks <= 10:
                for mask in range(1 << blocks):
                    mixed = [0]
                    expected = {0}
                    for i in range(size):
                        swap = (mask >> (i // (2 * s))) & 1
                        a = 1 + 2 * (i ^ (s * swap))
                        mixed.extend([a, a + 1])
                        if not swap:
                            expected.add(1 + 2*i)
                        elif i & s:
                            expected.update([1 + 2*i, 2 + 2*i])
                    assert greedy(columns, mixed) == expected
                    assert len(bases[0] - expected) == mask.bit_count() * s
            for e in sorted(flipped[s])[:(size + h - 1) // h]:
                assert e not in prices
                prices[e] = s
    for s in scales:
        assert sum(h if i == s else 1 for i in prices.values()) <= 2*len(columns)
    for s, t in combinations(scales, 2):
        assert flipped[s].isdisjoint(flipped[t])
        loss = len(bases[s] - bases[t])
        assert loss == size // 2
        paid = sum(h for e in prices if e in flipped[s] or e in flipped[t])
        assert loss <= paid


if __name__ == "__main__":
    for level in range(1, 9):
        check(level)
    print("Dyadic bases, inversion sets and clipped product bounds verified for h=1..8.")
