"""Check staged predictions against greedy on arbitrary frozen faces."""
from itertools import permutations
from random import Random
from check_release_context import subsets, greedy, scan, vamos


def check(rank, order, rng):
    E = frozenset(order)
    G = scan(rank, frozenset(), order)
    B = frozenset(x for x in E if rng.randrange(2))
    h = {x: rng.randrange(6) for x in E}
    groups = []
    todo = E
    while todo:
        j = min(i for i in set(h.values())
                if 2*sum(h[x] <= i for x in todo) >= len(todo))
        groups.append((todo, j))
        todo = frozenset(x for x in todo if h[x] < j)
    old = result = frozenset()
    mass = fee = scans = 0
    for P, j in reversed(groups):
        assert len(P) >= 2*len(old)
        assert len(P) <= 2*sum(h[x] <= j for x in E)
        pred = result | ((P-old) & B)
        result = scan(rank, B-P, [x for x in order if x in P])
        errors = len(pred ^ result)
        assert errors <= 2*len((B ^ G)-old)
        fee += errors*2**j
        mass += len(P)*2**(32-2**j)
        scans += len(P)
        old = P
    assert result == G and scans <= 2*len(E)
    assert fee <= 4*sum(2**h[x] for x in B ^ G)
    assert mass <= 4*sum(2**(32-2**h[x]) for x in E)


if __name__ == '__main__':
    rng = Random(719)
    for mask in range(16):
        cols = [1, 2, mask & 3, mask >> 2, 3]
        table = {a: len(greedy(cols, (), a)) for a in subsets(range(5))}
        for order in permutations(range(5)):
            check(table.__getitem__, order, rng)
    for order in permutations(range(8)):
        check(vamos, order, rng)
    print('42240 staged repairs checked')
