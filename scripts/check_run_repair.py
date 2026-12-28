"""Test switching between prefix-specific nested relaxations."""
from itertools import permutations
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_cyclic_split import subsets


def prepare(e, rank):
    table = {s: rank(s) for s in subsets(e)}
    color = {}
    for p in table:
        flat = frozenset(x for x in e if table[p | {x}] == table[p])
        d = frozenset(x for x in flat if table[flat - {x}] == table[flat])
        assert table[d]+len(p-d) == table[p]
        color[p] = d
    chains = []
    for f in sorted(set(color.values()), key=lambda s: (len(s), sorted(s))):
        target = next((c for c in chains if c[-1] <= f), None)
        if target is None:
            chains.append([f])
        else:
            target.append(f)
    lookup = {f: i for i, c in enumerate(chains) for f in c}
    return table, {p: lookup[d] for p, d in color.items()}, chains


def check(order, data, stats):
    table, colors, chains = data
    rank = table.__getitem__
    def visit(k, items):
        i = colors[k | {items[0]}]
        cap = rank(k | frozenset(items))-rank(k)
        # Run the laminar relaxation on this interval alone.
        quotas = [(f, rank(k | f.intersection(items))-rank(k)) for f in chains[i]]
        h = set()
        for x in items:
            if len(h) < cap and all(x not in f or len(h & f) < q for f, q in quotas):
                h.add(x)
        assert len(h) == cap
        if rank(k | h) == len(h) + rank(k):
            return h, 0
        assert any(colors[k | frozenset(items[:j])] != i for j in range(2, len(items)+1))
        m = len(items)//2
        a, u = visit(k, items[:m])
        b, v = visit(k | frozenset(items[:m]), items[m:])
        return a | b, len(items)+u+v
    result, cost = visit(frozenset(), order)
    names = [colors[frozenset(order[:j])] for j in range(1, len(order)+1)]
    changes = sum(i != j for i, j in zip(names, names[1:]))
    assert cost <= (changes.bit_length()+7)*len(order)
    assert result == scan(rank, frozenset(), order)
    stats[0] += 1
    stats[1] += int(cost > 0)
    stats[2] = max(stats[2], changes)


if __name__ == '__main__':
    rng = Random(401)
    data = prepare(frozenset(range(8)), vamos)
    stats = [0, 0, 0]
    for order in permutations(range(8)):
        check(order, data, stats)
    print('Vamos cases, splits, max changes', stats)
    stats = [0, 0, 0]
    for _ in range(500):
        n = rng.randrange(2, 10)
        cols = [rng.randrange(1 << rng.randrange(6)) for _ in range(n)]
        data = prepare(frozenset(range(n)), lambda s: len(greedy(cols, (), s)))
        for _ in range(10):
            check(rng.sample(range(n), n), data, stats)
    print('binary cases, splits, max changes', stats)
