"""Small binary tests of grouped lifts and the aggregate win-count code.

Enumerate every local key permutation independently when making public
splits, then every common order on the resulting list of nonleaf minors.
The caps are deliberately tiny. Each key and occurrence is a singleton bit
in its own space. Inside a key, earlier columns win ties.
"""
from collections import Counter
from functools import cache
from itertools import permutations, product
from random import Random

from check_future_trees import bits, forest, rank


def check(groups, cutoff, stats):
    cols = [v for group in groups for v in group]
    full = (1 << len(groups)) - 1
    keys = tuple(bits(full))
    masks = {}
    offset = 0
    for x, group in zip(keys, groups):
        masks[x] = ((1 << len(group)) - 1) << offset
        offset += len(group)
    owner = {i: x for x in keys for i in bits(masks[x])}

    @cache
    def expand(u):
        return sum(masks[x] for x in bits(u))

    @cache
    def r(s):
        return rank(cols[i.bit_length()-1] for i in bits(s))

    @cache
    def greedy(c, order):
        base = expand(c)
        for x in order:
            for i in bits(masks[x]):
                if r(base | i) > r(base):
                    base |= i
        return base ^ expand(c)

    @cache
    def arcs(c, u, b):
        # Test exchanges of individual occurrences before grouping.
        base = expand(c) | b
        return frozenset((owner[i], owner[j])
                         for i in bits(b) for j in bits(expand(u) ^ b)
                         if owner[i] != owner[j] and r(base ^ i ^ j) == r(base))

    def split(c, u, order):
        b = greedy(c, order)
        edges = arcs(c, u, b)
        stats['both_roles'] += bool({x for x, _ in edges} & {y for _, y in edges})
        cap = u.bit_count() - 1 if u.bit_count() <= 3 else cutoff + 1
        live = 0
        old = c
        parts = []
        for x in order:
            live |= x
            block = next(v for v in forest(live, edges)[0] if v & x)
            if block.bit_count() > cap:
                assert forest(block, arcs(old, block, b & expand(block)))[0] == (block,)
                parts.append((old, block ^ x, x, b & masks[x]))
                stats['rank_losing'] += r(expand(old | block)) > r(expand(old | (block ^ x)))
                old |= block
                live ^= block
        parts.append((old, live, 0, 0))
        layout = []
        for old, rest, trigger, winners in parts:
            restricted = arcs(old, rest, b & expand(rest))
            assert restricted == {(x,y) for x,y in edges if x & rest and y & rest}
            pieces = forest(rest, restricted)[0]
            assert all(p.bit_count() <= cap for p in pieces)
            layout.extend((old, p, 0) for p in pieces)
            if trigger:
                layout.append((None, trigger, winners))
        return tuple(layout)

    @cache
    def lifts(c, u):
        # Return the list of internal calls, concatenated order and lifted basis.
        if u.bit_count() <= cutoff:
            return [((), o, greedy(c, o)) for o in permutations(bits(u))]
        results = []
        for layout in {split(c, u, o) for o in permutations(bits(u))}:
            options = [lifts(old, p) if old is not None else [((), (p,), winners)]
                       for old, p, winners in layout]
            for children in product(*options):
                order = sum((o for _, o, _ in children), ())
                b = sum(w for _, _, w in children)
                assert greedy(c, order) == b
                edges = arcs(c, u, b)
                for (old, p, _), (_, _, w) in zip(layout, children):
                    if old is not None:
                        assert arcs(old, p, w) == {(x,y) for x,y in edges if x & p and y & p}
                nodes = ((c, u),) + sum((ns for ns, _, _ in children), ())
                results.append((nodes, order, b))
                stats['lifts'] += 1
        return results

    for nodes in {ns for ns, _, _ in lifts(0, full)}:
        stats['call_lists'] += 1
        stats['multilevel'] += len(nodes) > 1
        decoded = {}
        for order in permutations(keys):
            bases = tuple(greedy(c, tuple(x for x in order if x & u)) for c, u in nodes)
            totals = tuple(sum((b & masks[x]).bit_count() for b in bases) for x in keys)
            assert decoded.setdefault(totals, bases) == bases
            stats['orders'] += 1
        stats['codes'] += len(decoded)


if __name__ == '__main__':
    stats = Counter()
    for a, b, c in product(range(8), repeat=3):
        check([[1, a], [2], [4, b], [c]], 1, stats)
    print('All binary [I3 | A]:', dict(stats))
    rng = Random(0)
    for sizes in ((2, 1, 3, 2), (1, 2, 3, 1, 2)):
        for _ in range(10):
            groups = [[rng.randrange(32) for _ in range(k)] for k in sizes]
            check(groups, 1, stats)
            if len(groups) == 5:
                check(groups, 2, stats)
    assert all(stats[k] for k in ('both_roles', 'rank_losing', 'multilevel'))
    print('Including larger cases:', dict(stats))
