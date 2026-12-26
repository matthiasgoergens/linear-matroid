"""Audit the proof with the true ranks. Direct maxima here are a test oracle."""
from itertools import permutations
from random import Random
from check_free_merge import binary
from check_batch_repair import vamos
from delay_packs import bits, prepare


def check(rank, order, levels):
    w = {x: i for i, x in enumerate(order)}
    hist, basis, adj = prepare(rank, sum(order), levels, lambda x, y: w[x] < w[y])
    losers = set()
    bad = {}
    for y, ns in adj.items():
        x = max(bits(ns | y), key=w.get)
        losers.add(x)
        if x != y:
            bad[y] = x
    prefix = 0
    for x in order:
        if x in losers:
            assert rank(prefix | x) == rank(prefix)
        prefix |= x
    old = w.copy()
    pending = set(bad)
    for j, stage in enumerate(hist):
        for block, pairs in stage:
            rows = []
            for pair in pairs:
                key = w[pair[-1]]
                hits = [(bad[y], y) for y in pair if y in pending and w[bad[y]] <= key]
                if hits:
                    assert len(hits) <= 2**j
                    for x, y in hits:
                        assert not x & block and old[y] < w[x] <= key
                        assert all(w[z] < w[x] and not adj[t] & x for z, t in rows)
                        pending.remove(y)
                    rows.append(hits[0])
                old.update(dict.fromkeys(pair, key))
    assert not pending
    return len(bad)


if __name__ == '__main__':
    v = [vamos(set(i for i in range(8) if 1 << i & mask)) for mask in range(256)]
    total = sum(check(v.__getitem__, order, [[15, 240], [255]])
                for order in permutations(bits(255)))
    rng = Random(294)
    for _ in range(1000):
        n = rng.randint(4, 11)
        r = binary([rng.randrange(1 << (n//2)) for _ in range(n)])
        labels = list(bits((1 << n)-1))
        blocks = labels[:]
        levels = []
        while len(blocks) > 1:
            rng.shuffle(blocks)
            blocks = [sum(blocks[i:i+2]) for i in range(0, len(blocks), 2)]
            levels.append(blocks)
        rng.shuffle(labels)
        total += check(r.__getitem__, labels, levels)
    print('40320 Vamos orders and 1000 binary layouts passed,', total, 'bad outsiders')
