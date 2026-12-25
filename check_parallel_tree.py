"""Check every prefix partition and all filter claims."""
from itertools import combinations, permutations, product
from random import Random
from check_batch_repair import scan, vamos
from check_circuit_birth import binary
from parallel_tree import prepare, candidates

rng = Random(10791)


def test(rank, A, order):
    B = set(order) - A
    key = dict(zip(order, range(len(order))))
    def batch(op, sets):
        assert all(s <= A for s in sets)
        return [op(s, key=key.get) for s in sets]
    tree = prepare(rank, A, B, lambda ss: batch(min, ss), lambda ss: batch(max, ss), rng)
    distinct = {a for _, _, a in tree if a is not None}
    P = set()
    width_two = True
    births = set()
    for x in [None] + [y for y in order if y in A]:
        if x is not None:
            if any(rank(P | set(t) | {x}) == rank(P | set(t))
                   for i in (1, 2) for t in combinations(B, i)):
                births.add(x)
            P.add(x)
        comp = {b:b for b in B | {None}}
        for b,c,a in tree:
            if a is None or a in P:
                i,j = comp[b],comp[c]
                assert i != j
                comp = {u:i if v == j else v for u,v in comp.items()}
        for b,c in combinations(B | {None}, 2):
            U, V = P | ({b}-{None}), P | ({c}-{None})
            assert (comp[b] == comp[c]) == (rank(U) == rank(V) == rank(U | V))
        width_two &= len(set(comp.values()))-1 == rank(P | B)-len(P)
    assert births == distinct
    dated = [a for _, _, a in tree if a is not None]
    assert width_two == (len(dated) == len(distinct))
    if rank(B) == len(B) == len(A):
        assert width_two == (distinct == A)
    got = candidates(A, B, tree, lambda a,b: key[a] < key[b], rng)
    assert scan(rank, set(), order) <= got
    assert len(got) == len(order)-len(distinct)
    return len(distinct)


if __name__ == '__main__':
    n = 0
    for extra in product(range(8), repeat=3):
        rank = binary((1,2,4)+extra)
        for a in permutations(range(3)):
            for o in [list(a)+[3,4,5], [3,a[0],4,a[1],5,a[2]]]:
                test(rank, set(a), o)
                n += 1
    for _ in range(1000):
        o = rng.sample(range(8), 8)
        test(vamos, scan(vamos, set(), rng.sample(o,8)), o)
    for _ in range(300):
        r = rng.randrange(2,10)
        cols = [1<<j for j in range(r)] + [rng.randrange(1<<r) for _ in range(19)]
        test(binary(cols), set(range(r)), rng.sample(range(len(cols)),len(cols)))
    print(n, 'binary rank-three cases, 1000 Vámos and 300 larger binary cases passed')
