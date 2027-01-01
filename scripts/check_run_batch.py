"""Exhaust the lower-key compression test for grouped quota rows.

Masks encode increasing true price by increasing bit index. The proxy
only uses public cliques, samples and a public tie rule. Its error budget
uses the hidden boundary and intersection fibres of INTERVAL_PRICES.
"""
from collections import Counter, defaultdict
from itertools import permutations

from check_layer_walk import bits, families, subsets


def partitions(rows):
    """Every way to cut this fixed row order into consecutive groups."""
    if not rows:
        yield []
        return
    for k in range(1, len(rows) + 1):
        for rest in partitions(rows[k:]):
            yield [rows[:k]] + rest


def check(rank, groups, width):
    full = len(rank) - 1
    labels = tuple(bits(full))

    def greedy(order, fixed=0):
        chosen = 0
        for x in order:
            if rank[fixed | chosen | x] > rank[fixed | chosen]:
                chosen |= x
        return chosen

    g = greedy(labels)
    pred = {x: x for x in labels}

    def clique(mask):
        for x in bits(mask):
            pred[x] |= mask & (x-1)

    intersections, cutoff, chunk = [], [], {}
    for h, rows in enumerate(groups):
        i, j = full, 0
        for row in rows:
            i &= row
            j |= row
        # Compare the whole boundary, but split the intersection into
        # arbitrary public chunks before comparing within each chunk.
        clique(j ^ i)
        pos = tuple(bits(i))
        for start in range(0, len(pos), width):
            block = pos[start:start+width]
            clique(sum(block))
            for x in block:
                chunk[h, x] = start
        intersections.append(i)
        w = greedy(bits(j ^ i), i)
        tight = any((g & row).bit_count() == rank[row] for row in rows)
        cutoff.append((g & j & ~w).bit_length() if tight else full+1)

    # Compute the transitive closure. Use the largest public ID first
    # among available labels, to avoid trivially recovering true order.
    for x in labels:
        for y in bits(pred[x] ^ x):
            pred[x] |= pred[y]
    tie = {}
    left = full
    while left:
        x = max(y for y in bits(left) if pred[y] & left == y)
        tie[x] = len(tie)
        left ^= x

    fibres = defaultdict(int)
    for y in bits(full ^ g):
        witness = next(h for h, rows in enumerate(groups) for row in rows
                       if row & y and (g & row).bit_count() == rank[row]
                       and (g & row) < y)
        if intersections[witness] & y:
            owner = min((h for h, i in enumerate(intersections) if i & y),
                        key=lambda h: (cutoff[h], h))
            fibre = (owner, chunk[owner, y])
        else:
            fibre = (witness, -1)
        assert cutoff[fibre[0]] < y.bit_length()
        fibres[fibre] |= y
    for fibre in fibres.values():
        for y in bits(fibre):
            assert pred[y] & fibre == fibre & ((y << 1) - 1)
            for b in bits(g):
                if rank[(g ^ b) | y] == rank[full] and not b & pred[y]:
                    assert b < (fibre & -fibre)

    result = Counter(groupings=1)
    for sample in subsets(full):
        proxy = sorted(labels, key=lambda x: ((pred[x] & sample).bit_length(), tie[x]))
        answer = greedy(proxy)
        miss = (g & ~answer).bit_count()
        budget = 0
        for f in fibres.values():
            hit = sample & f
            budget += (f & ((hit & -hit) - 1)).bit_count()
        assert miss <= budget, (groups, sample, proxy, miss, budget)
        result['samples'] += 1
        result['nonzero misses'] += miss > 0
        result['positive tight'] += 0 < miss == budget
    return result


if __name__ == '__main__':
    total = Counter()
    for bases in families(4):
        r = [max((z & b).bit_count() for b in bases) for z in range(16)]
        circuits = [z for z in range(1, 16)
                    if r[z] == z.bit_count()-1 and all(r[z ^ x] == r[z] for x in bits(z))]
        for rows in permutations(circuits):
            for groups in partitions(rows):
                total.update(check(r, groups, 4))
    print('All four-label matroids and circuit-row orders', dict(total))

    # Interleaved classes of four, each capped at two, with a root cap
    # of five. Insert redundant supersets so a single group can have
    # several intersection chunks as well as a nonempty boundary.
    classes = [sum(1 << k for k in range(j, 12, 3)) for j in range(3)]
    r = [min(5, sum(min(2, (z & c).bit_count()) for c in classes)) for z in range(4096)]
    rows = tuple(x for j, c in enumerate(classes)
                 for x in (c, c | (1 << ((j+1) % 3)))) + (4095,)
    total = Counter()
    for groups in partitions(rows):
        total.update(check(r, groups, 2))
    print('Twelve labels, chunks of two', dict(total))
