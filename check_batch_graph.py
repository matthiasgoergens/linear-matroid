"""Compare the graph criterion with all reachable endpoint orders."""
from itertools import permutations, combinations
from random import Random
from check_range_cube import greedy


def dag(labels, edges):
    left = set(labels)
    while left:
        sources = left - {y for x,y in edges if x in left}
        if not sources:
            return False
        left -= sources
    return True


def trial(cols, p, labels, fano=False):
    scans = []
    for order in permutations(labels):
        a = {x:i for i,x in enumerate(order)}
        if all(a[x] < a[y] for x,y in p):
            g = greedy(order, cols)
            scans.append((a, frozenset(x for x in labels if (g >> x) & 1)))
    actual = set()
    for a, A in scans:
        # In the new list y must follow the whole old prefix through
        # each old predecessor. This is sufficient by placing in list order.
        forced = {(z,y) for x,y in p for z in labels if a[z] <= a[x]}
        for b, B in scans:
            if (A,B) not in actual and all(b[x] < b[y] for x,y in forced):
                actual.add((A,B))
    bases = {B for a,B in scans}
    def exchange(A):
        return {(x,y) for x in A for y in labels if y not in A and
                greedy(sorted(A-{x}|{y}), cols).bit_count() == len(A)}
    E = {A:exchange(A) for A in bases}
    shortcut = {B:{(x,z) for x,y in p for j,z in E[B] if y == j} for B in bases}
    predicted = {(A,B) for A in bases for B in bases if dag(labels,p|E[A]|shortcut[B])}
    assert actual == predicted
    if fano:
        assert len(bases) == 13
        assert max(len(B-A) for A,B in actual) == 2
        assert len({B & {1,3,7} for B in bases}) == 8
        assert sum(not A & B for A in bases for B in bases) == 16
        assert all(any((y,x) in shortcut[B] for x,y in E[A])
                   for A in bases for B in bases if not A & B)
        print('Fano extensions, bases, ordered reachable pairs:', len(scans),len(bases),len(actual))
    return len(bases)**2


if __name__ == '__main__':
    trial(list(range(8)), {(3,1),(3,2),(5,2),(7,4)}, range(1,8), True)
    rng = Random(780)
    tested = 0
    for _ in range(200):
        labels = range(6)
        p = {(x,y) for x,y in combinations(labels,2) if rng.random() < .33}
        tested += trial([rng.randrange(8) for _ in labels], p, labels)
    print('Ordered basis pairs in random binary instances:', tested)
