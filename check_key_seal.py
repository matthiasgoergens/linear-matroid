"""Check sealing on keys with repeated occurrences and public ID tie breaks."""
from collections import Counter
from itertools import combinations
from math import comb
from random import Random

from check_boundary import greedy
from check_seal import parts


def check(columns, key, order, actual, a):
    keys = set(order)
    copies = {i: {x for x, j in enumerate(key) if j == i} for i in keys}

    def expand(group):
        return set().union(*(copies[i] for i in group))

    def scan(sequence):
        return [x for i in sequence for x in sorted(copies[i])]

    A = greedy(columns, (), scan(order))
    arcs = {(key[x], key[y]) for x in A for y in set(range(len(key))) - A
            if key[x] != key[y] and greedy(columns, A-{x}, [y])}
    assert all(order.index(i) < order.index(j) for i, j in arcs)
    stats = Counter(plans=1)
    active, blocks, triggers = set(), [], []
    for i in order:
        active.add(i)
        group, = [U for U in parts(active, arcs)[0] if i in U]
        if len(group) > a:
            blocks.append(group)
            triggers.append(i)
            active -= group
    blocks.extend(parts(active, arcs)[0])
    assert len(triggers)*(a+1) <= len(keys)
    block = {i: k for k, U in enumerate(blocks) for i in U}
    crossing = {(i, j) for i, j in arcs if block[i] != block[j]}
    for i, j in crossing:
        assert block[i] < block[j] and block[i] < len(triggers)
        trigger = triggers[block[i]]
        assert order.index(i) <= order.index(trigger) < order.index(j)
    children = [V for U in blocks for V in parts(U-set(triggers), arcs)[0]]
    assert all(len(V) <= a for V in children)

    forest = [edge for U in blocks for edge in parts(U, arcs)[1]]

    def degrees(edges):
        return Counter(x for x, _ in edges), Counter(y for _, y in edges)

    if comb(len(arcs), len(forest)) <= 5000:
        degrees_sent = degrees(forest)
        count = 0
        for candidate in combinations(arcs, len(forest)):
            if degrees(candidate) != degrees_sent:
                continue
            groups, kept = parts(keys, candidate)
            if len(kept) == len(candidate):
                assert set(map(frozenset, groups)) == set(map(frozenset, blocks))
                count += 1
        assert count
        stats['decoded'] += 1
        stats['alternative forests'] += count-1

    improving = {(i, j) for i, j in crossing if actual.index(j) < actual.index(i)}
    charge = min(len(expand(C)) for r in range(len(keys)+1)
                 for C in combinations(keys, r)
                 if all(i in C or j in C for i, j in improving))
    true_order = scan(actual)
    optimum = greedy(columns, (), true_order)

    def project(group):
        V = expand(group)
        return greedy(columns, A-V, [x for x in true_order if x in V])

    full = set().union(*(project(U) for U in blocks))
    forced = expand(triggers)
    result = (A & forced).union(*(project(V) for V in children))
    # Force the candidate bits within each block before splitting it.
    for U in blocks:
        V = expand(U)
        fixed = A & V & forced
        rest = greedy(columns, (A-V) | fixed, [x for x in true_order if x in V-forced])
        assert result & V == fixed | rest
    assert greedy(columns, (), result) == result
    assert len(full) == len(result) == len(optimum)
    assert len(optimum-full) <= charge
    assert len(full-result) <= len(forced)
    assert len(optimum-result) <= charge + len(forced)
    stats['mixed triggers'] += sum(bool(copies[i] & A and copies[i]-A) for i in triggers)
    stats['crossings'] += len(crossing)
    stats['improving crossings'] += len(improving)
    stats['cover needed'] += len(optimum-result) > len(forced)
    stats['trigger charge needed'] += len(optimum-result) > charge
    stats['misses'] += len(optimum-result)
    return stats


if __name__ == '__main__':
    rng = Random(51472)
    total = Counter()
    for _ in range(500):
        k = rng.randint(3, 7)
        key = list(range(k)) + [rng.randrange(k) for _ in range(rng.randint(1, k))]
        rng.shuffle(key)
        dim = rng.randint(2, len(key)-1)
        columns = [rng.getrandbits(dim) for _ in key]
        actual = rng.sample(range(k), k)
        a = rng.randint(1, k-1)
        exact = check(columns, key, actual, actual, a)
        assert not exact['misses']
        total.update(exact)
        total.update(check(columns, key, rng.sample(range(k), k), actual, a))
    assert total['mixed triggers'] and total['alternative forests']
    assert total['cover needed'] and total['trigger charge needed']
    print(dict(total))
