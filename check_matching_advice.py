"""Exhaust the first two packet levels and sample a three-level hierarchy."""
from itertools import product
from random import Random


def experiment(ms, bits):
    """ms lists the log arities bottom up. Identities are never permuted."""
    n = 1 << sum(ms)
    packets = [[i] for i in range(n)]
    rows = []
    stream = iter(bits)
    for m in ms:
        b, size = 1 << m, len(packets[0])
        assert m <= size
        groups = [packets[i:i+b] for i in range(0, len(packets), b)]
        bins = [[group] for group in groups]
        for _ in range(m):
            matching, truth = [], []
            for j, group in enumerate(bins):
                nxt = []
                for cell in group:
                    low, high = [], []
                    for left, right in zip(cell[::2], cell[1::2]):
                        # Public order of identities, independent of internal keys.
                        matching.extend(zip(sorted(left), sorted(right)))
                        flip = next(stream)
                        truth.append(flip)
                        low.append(right if flip else left)
                        high.append(left if flip else right)
                    nxt.extend([low, high])
                bins[j] = nxt
            assert sorted(x for pair in matching for x in pair) == list(range(n))
            rows.append((size, tuple(matching), tuple(truth)))
        packets = [[x for cell in group for packet in cell for x in packet]
                   for group in bins]
    assert next(stream, None) is None
    (order,) = packets
    pos = {x: i for i, x in enumerate(order)}
    for size, matching, truth in rows:
        got = [pos[x] > pos[y] for x, y in matching]
        assert got == [bit for bit in truth for _ in range(size)]
    return tuple(order), rows


def check(ms, exhaustive):
    n = 1 << sum(ms)
    count = sum(m * (n >> (1 + sum(ms[:j]))) for j, m in enumerate(ms))
    rng = Random(23)
    trials = (product(range(2), repeat=count) if exhaustive else
              ([rng.randrange(2) for _ in range(count)] for _ in range(200)))
    seen, queries = set(), {}
    for data in trials:
        order, rows = experiment(ms, data)
        if exhaustive:
            assert order not in seen
        seen.add(order)
        start = 0
        for _, matching, truth in rows:
            prefix = tuple(data[:start])
            assert queries.setdefault(prefix, matching) == matching
            start += len(truth)
        assert start == count
    print(ms, n, 'labels,', count, 'bits,', len(seen), 'distinct orders')


if __name__ == '__main__':
    check([1, 2], True)
    check([1, 2, 5], False)
