"""Check prefix relays when an internal vertex stops before its descendants."""
from itertools import product
from random import Random

from check_split_forest import dsu


def encode(parent, words, demand, h, flip):
    n = len(parent)
    reach = list(demand)
    bits = []
    for x in reversed(range(n)):  # Parents precede children, -1 denotes a root.
        p = parent[x]
        if p < 0:
            continue
        cap = flip + h - (words[x] ^ words[p]).bit_length()
        sent = min(cap, reach[x])
        bits.extend([1] * (reach[x] - sent))
        bits.append(0)
        if flip:
            bits.append(int(reach[x] >= cap))
        reach[p] = max(reach[p], sent)

    # Compute seeds independently using full prefix components.
    counts, root_bits = [], 0
    for d in range(h):
        find, join = dsu(n)
        for x, p in enumerate(parent):
            if p >= 0 and words[x] >> (h-d-1+flip) == words[p] >> (h-d-1+flip):
                join(p, x)  # The highest vertex is the representative.
        roots = sorted({find(x) for x in range(n) if demand[x] > d})
        counts.append(len(roots))
        root_bits += sum(parent[v] < 0 for v in roots)
        bits.extend(words[x] >> (h-d-1) & 1 for x in roots)
    return bits, counts, root_bits


def decode(parent, demand, bits, h, use_flip):
    reach = list(demand)
    n = len(parent)
    sent, flip = [0]*n, [0]*n
    for x in reversed(range(n)):
        p = parent[x]
        if p < 0:
            continue
        sent[x] = reach[x]
        while next(bits):
            sent[x] -= 1
        if use_flip:
            flip[x] = next(bits)
        reach[p] = max(reach[p], sent[x])

    out, counts = [0]*n, [0]*h
    for d in range(h):
        for x, p in enumerate(parent):
            if reach[x] <= d:
                continue
            if sent[x] <= d:
                counts[d] += 1
                bit = next(bits)
            else:
                bit = (out[p] & 1) ^ (flip[x] and sent[x] == d+1)
            out[x] = 2*out[x] + bit
    assert next(bits, None) is None
    return [v >> (r-j) for v, r, j in zip(out, reach, demand)], counts


def check(parent, words, demand, h):
    for flip in (0, 1):
        bits, counts, root_bits = encode(parent, words, demand, h, flip)
        out, used = decode(parent, demand, iter(bits), h, flip)
        assert used == counts
        assert out == [v >> (h-j) for v, j in zip(words, demand)]
        edges = sum(p >= 0 for p in parent)
        assert len(bits) == (1+flip)*edges + 2*sum(counts) - root_bits


if __name__ == '__main__':
    trials = 0
    for n, h in ((4, 1), (3, 2)):
        for parent in product(*(range(-1, i) for i in range(n))):
            for words in product(range(1 << h), repeat=n):
                for demand in product(range(h+1), repeat=n):
                    check(parent, words, demand, h)
                    trials += 1
    rng = Random(24062)
    for _ in range(3000):
        n, h = rng.randrange(60), rng.randrange(18)
        check([rng.randrange(-1, i) for i in range(n)],
              [rng.getrandbits(h) for _ in range(n)],
              [rng.randrange(h+1) for _ in range(n)], h)
    print(trials, 'exhaustive and 3000 random cases passed')
