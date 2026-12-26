"""Rebase a grouped greedy order repeatedly, preserving one sealing plan."""
from collections import Counter
from random import Random

from check_boundary import greedy
from check_seal import parts


def trial(rng, k):
    keys = range(k)
    key = list(keys) + [rng.randrange(k) for _ in range(rng.randint(1, k))]
    rng.shuffle(key)
    dim = rng.randint(2, len(key)-1)
    cols = [rng.getrandbits(dim) for _ in key]
    actual = rng.sample(keys, k)
    rank = {i: actual.index(i) for i in keys}
    a = rng.randint(1, k//2)

    def graph(order):
        labels = range(len(key))
        basis = greedy(cols, (), sorted(labels, key=lambda x: order.index(key[x])))
        arcs = {(key[x], key[y]) for x in basis for y in labels if y not in basis
                and key[x] != key[y] and greedy(cols, basis-{x}, [y])}
        return basis, arcs

    basis, arcs = graph(actual)
    active, blocks, triggers = set(), [], []
    for x in actual:
        active.add(x)
        group, = [U for U in parts(active, arcs)[0] if x in U]
        if len(group) > a:
            blocks.append(group)
            triggers.append(x)
            active -= group
    blocks.extend(parts(active, arcs)[0])
    block = {x: j for j, U in enumerate(blocks) for x in U}

    def pieces(edges):
        return {frozenset(V) for U in blocks for V in parts(U-set(triggers), edges)[0]}

    original = pieces(arcs)
    assert all(len(V) <= a for V in original)
    anchors = {x for x in keys if rng.randrange(3) == 0}
    r = [2*sum(rank[y] < rank[x] for y in anchors) + (x in anchors) for x in keys]
    s = [2*sum(rank[y] <= rank[t] for y in anchors) for t in triggers]
    lo = [r[x] if x in anchors else 0 for x in keys]
    hi = [r[x] if x in anchors else 2*len(anchors) for x in keys]
    good = set()
    stats = Counter(instances=1)
    for turn in range(4):
        for x in keys:
            if x not in anchors:
                lo[x] = 2*rng.randint(lo[x]//2, r[x]//2)
                hi[x] = 2*rng.randint(r[x]//2, hi[x]//2)
            assert lo[x] <= r[x] <= hi[x]
        eligible = {x for x in keys if x not in triggers
                    and (block[x] >= len(s) or hi[x] < s[block[x]])
                    and all(lo[x] >= s[block[y]] for y, z in arcs
                            if z == x and block[y] != block[x])}
        assert good <= eligible
        good |= {x for x in eligible if rng.randrange(3)}
        order = sorted(keys, key=lambda x: (lo[x], 1, x) if x in good else (r[x], 0, rank[x]))
        new, edges = graph(order)
        assert all(len(parts(U, edges)[0]) == 1 for U in blocks)
        assert pieces(edges) == original
        assert {x for x in new ^ basis if key[x] in triggers} == set()
        for x, y in edges:
            i = block[x]
            if i == block[y]:
                continue
            assert i < block[y] and i < len(triggers)
            if y in good:
                assert lo[y] >= s[i]
            else:
                assert rank[y] > rank[triggers[i]]
            stats['crossings'] += 1
            stats['new crossings'] += (x, y) not in arcs
            stats['good heads'] += y in good
        stats['rounds'] += 1
        stats['basis changes'] += new != basis
        stats['later changes'] += turn > 0 and new != basis
        basis, arcs = new, edges
    return stats


if __name__ == '__main__':
    rng = Random(1752)
    total = Counter()
    for _ in range(1000):
        total.update(trial(rng, rng.randint(4, 12)))
    assert total['later changes'] and total['new crossings'] and total['good heads']
    print(dict(total))
