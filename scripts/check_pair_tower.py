"""Exhaust all nonempty rank-three basis families on six labels."""
from collections import Counter
from itertools import combinations, permutations
from random import Random
from pair_tower import subsets, prepare, certify
from check_batch_repair import scan

E = frozenset(range(6))
SUB = list(subsets(E))
TRIPLES = [s for s in SUB if len(s) == 3]


def families():
    # For each chosen B and b in B, every chosen H not containing b
    # must meet the set of valid replacements of b.
    rows = []
    containing = [sum(1 << i for i, b in enumerate(TRIPLES) if x in b) for x in E]
    for b in TRIPLES:
        rows.append([(containing[x], [(1 << TRIPLES.index(b-{x} | {y}), containing[y])
                                     for y in E-b]) for x in b])

    def valid(mask):
        rest = mask
        while rest:
            bit = rest & -rest
            rest -= bit
            for same, tests in rows[bit.bit_length()-1]:
                need = mask & ~same
                for probe, cover in tests:
                    if mask & probe:
                        need &= ~cover
                if need:
                    return False
        return True

    for mask in range(1, 1 << len(TRIPLES)):
        if valid(mask):
            yield [b for i, b in enumerate(TRIPLES) if mask >> i & 1]


def forbidden(rank):
    for k in SUB:
        if rank(k) != 1:
            continue
        pairs = [frozenset(p) for p in combinations(E-k, 2)
                 if rank(k | set(p)) == 2 and all(rank(k | {x}) == 2 for x in p)]
        if any(rank(k | a | b) == 3 for a, b in combinations(pairs, 2)):
            return True
    return False


def run():
    stats, rng = Counter(), Random(102)
    for bases in families():
        stats['matroids'] += 1
        rank = {s: max(len(s & b) for b in bases) for s in SUB}.__getitem__
        if forbidden(rank):
            stats['excluded'] += 1
            continue
        plan = prepare(E, rank)
        p = plan[0].accepts
        stats['paired size '+str(p)] += 1
        cyclic = [s for s in SUB if all(rank(s-{x}) == rank(s) for x in s)
                  and all(rank(s | {x}) > rank(s) for x in E-s)]
        heights = {}
        for s in cyclic:
            heights[s] = max((heights[u]+1 for u in heights if u < s), default=0)
        assert max(heights.values()) == p
        # Include every order for the two disjoint circuit hyperplanes.
        exhaustive = len(bases) == 18 and E-set(TRIPLES[0]) not in bases and TRIPLES[0] not in bases
        orders = permutations(E) if exhaustive else [rng.sample(sorted(E), 6) for _ in range(5)]
        for order in orders:
            pos = {x: i for i, x in enumerate(order)}
            w, l, _ = certify(plan, lambda x, y: pos[x] < pos[y])
            g = scan(rank, frozenset(), order)
            assert len(w) == len(l) == p and w <= g and not l & g
            assert w | scan(rank, frozenset(w), [x for x in order if x not in w | l]) == g
            stats['orders'] += 1
    print(dict(stats))


if __name__ == '__main__':
    run()
