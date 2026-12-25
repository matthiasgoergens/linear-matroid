"""Exact rational tests of heavy-path searches for correlated stopped paths.

The oracle takes a leaf boundary; the simulator sees only its comparison bit.
An auxiliary bucket distribution need not describe the real completions.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random


def mass(weights):
    return sum(weights.values(), Fraction())


def buckets(weights, label, prefix, height):
    # A bucket is the sibling subtree at a heavy step, or the heavy leaf.
    path = prefix
    nodes = []
    while len(path) < height:
        w = [sum((v for t, v in weights.items() if t[label].startswith(path + b)),
                 Fraction()) for b in '01']
        bit = int(w[1] > w[0])
        nodes.append(path + str(1-bit))
        path += str(bit)
    nodes.append(path)
    table = {node: {} for node in sorted(nodes)}
    for t, v in weights.items():
        p = t[label]
        compatible = [q for q in table if p.startswith(q) or q.startswith(p)]
        assert compatible
        for q in compatible:
            table[q][t] = v / len(compatible)
    total = mass(weights)
    assert sum(map(mass, table.values())) == total
    assert all(2*mass(row) <= total for q, row in table.items() if q != path)
    return table, path


def locate(table, height, compare, stats):
    cells = [(q, mass(row)) for q, row in table.items()]
    while cells:
        before = sum(v for _, v in cells)
        running = Fraction()
        for j, (q, v) in enumerate(cells):
            running += v
            if 2*running >= before:
                break
        lo = int(q, 2) << (height-len(q))
        hi = lo + (1 << (height-len(q)))
        stats['probes'] += 1
        if compare(lo):
            cells = cells[:j]
        elif not compare(hi):
            cells = cells[j+1:]
        else:
            assert v > 0
            return q
        assert 0 < 2*sum(v for _, v in cells) <= before
        stats['halvings'] += 1
    raise AssertionError('lost the actual leaf')


def run(weights, truth, leaves, height, stats, rng):
    n = len(leaves)
    assert all(s.startswith(t) and len(s) == height for s, t in zip(leaves, truth))
    initial = mass(weights)
    true_weight = weights[truth]
    public, cached = ['']*n, ['']*n
    bounds = [[0, 1 << height] for _ in leaves]
    previous = stats.copy()
    ambiguous = set()
    while tuple(public) != truth:
        # A public request reveals continuation but not the answer.
        active = [i for i in range(n) if public[i] != truth[i]]
        i = rng.choice(active)
        p = public[i]
        weights = {t: v for t, v in weights.items()
                   if t[i].startswith(p) and len(t[i]) > len(p)}
        assert truth in weights
        if p == cached[i]:
            assert i not in ambiguous
            table, heavy = buckets(weights, i, p, height)

            def compare(boundary):
                lo, hi = bounds[i]
                if hi <= boundary:
                    return True
                if lo >= boundary:
                    return False
                stats['comparisons'] += 1
                if int(leaves[i], 2) < boundary:
                    bounds[i][1] = boundary
                    return True
                bounds[i][0] = boundary
                return False

            q = locate(table, height, compare, stats)
            assert leaves[i].startswith(q)
            assert bounds[i] == [int(q, 2) << (height-len(q)),
                                 (int(q, 2)+1) << (height-len(q))]
            cached[i] = q
            if q == heavy:
                stats['heavy hits'] += 1
                stats['overweight leaves'] += 2*mass(table[q]) > mass(weights)
            else:
                assert 2*mass(table[q]) <= mass(weights)
                stats['nonleaf hits'] += 1
            if table[q][truth] < weights[truth]:
                ambiguous.add(i)
                assert q.startswith(truth[i])
                stats['ambiguous'] += 1
            weights = table[q]
        else:
            stats['free bits'] += 1
        public[i] = cached[i][:len(p)+1]
        assert truth[i].startswith(public[i])
        weights = {t: v for t, v in weights.items() if t[i].startswith(public[i])}
        assert weights[truth]*(height+1)**len(ambiguous) >= true_weight
        stats['requests'] += 1

    bill = stats - previous
    budget = initial*(height+1)**len(ambiguous)/true_weight
    assert 2**bill['halvings'] <= budget
    assert 2**bill['nonleaf hits'] <= budget
    assert bill['heavy hits'] <= n
    assert bill['comparisons'] <= 2*bill['probes']
    assert bill['probes'] == bill['halvings']+bill['nonleaf hits']+bill['heavy hits']
    assert 2**max(0, bill['comparisons']-2*n) <= budget**4
    stats['runs'] += 1


if __name__ == '__main__':
    rng = Random(3112)
    stats = Counter()
    # Exhaust all completions of all pairs of paths at height three.
    strings = [''] + [format(z, f'0{d}b') for d in range(1, 4) for z in range(1 << d)]
    weights = {t: Fraction(rng.randint(1, 50)) for t in product(strings, repeat=2)}
    for leaf in product(strings[-8:], repeat=2):
        for lengths in product(range(4), repeat=2):
            truth = tuple(x[:d] for x, d in zip(leaf, lengths))
            run(weights, truth, leaf, 3, stats, rng)
    for _ in range(500):
        h, n = rng.randrange(1, 11), rng.randrange(1, 7)
        weights = {}
        for _ in range(rng.randint(1, 32)):
            t = tuple(format(rng.randrange(1 << h), f'0{h}b')[:rng.randrange(h+1)]
                      for _ in range(n))
            weights[t] = Fraction(rng.randrange(1, 250), rng.randrange(1, 12))
        truth = rng.choice(list(weights))
        leaves = [p + ''.join(rng.choices('01', k=h-len(p))) for p in truth]
        run(weights, truth, leaves, h, stats, rng)
    assert stats['ambiguous'] and stats['overweight leaves'] and stats['halvings']
    print(dict(stats))
