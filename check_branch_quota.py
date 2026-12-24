"""Compare with independent enumeration of all ranks and marginals."""
from itertools import product
from branch_quota import best
from check_pair_tower import families, SUB


def candidates():
    for a, b, r in product(range(3), range(3), range(7)):
        if not max(a, b) <= r <= a+b+2:
            continue
        def rank(s):
            return min(r, min(a, len(s & {0, 1})) + min(b, len(s & {2, 3}))
                       + len(s & {4, 5}))
        rises = {(s, x) for s in SUB for x in s if rank(s) > rank(s-{x})}
        yield (a, b, r), rises


def check():
    qs = dict(candidates())
    tree = [([0, 1], []), ([2, 3], []), ([4, 5], [0, 1])]
    count = 0
    for bases in families():
        rank = {s: max(len(s & b) for b in bases) for s in SUB}
        circuits = [s for s in SUB if rank[s] < len(s)
                    and all(rank[s-{x}] == len(s)-1 for x in s)]
        rises = {(s, x) for s in SUB for x in s if rank[s] > rank[s-{x}]}
        optimum = max(q[-1] for q, u in qs.items() if u <= rises)
        q = best(tree, circuits)
        assert qs[q] <= rises and q[-1] == optimum
        count += 1
    c = frozenset(range(4))
    safe = [q for q, u in qs.items() if all(not (c <= s and x in c) for s, x in u)]
    assert (1, 1, 4) in safe and (2, 1, 2) in safe
    assert all(a < 2 or b < 1 or r < 4 for a, b, r in safe)
    assert best(tree, [c])[-1] == 4
    print(count, 'matroids,', len(qs), 'normalised vectors each')


if __name__ == '__main__':
    check()
