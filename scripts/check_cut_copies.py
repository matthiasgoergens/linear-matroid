"""Check all maximizing splits and all coarser tests on a triangle core."""
from itertools import combinations
from random import Random

from check_diagonal_repair import cut, dual, solve


def subsets(xs):
    for i in range(len(xs) + 1):
        yield from map(set, combinations(xs, i))


def check():
    rng = Random(244)
    a = d = 3
    g = 3*d + 1
    t = 72
    D = a*g + 2
    groups = set(range(a))
    # A label is (index, group, side). The first t indices are anchors.
    blocks = {(i, j): {(k, i, j) for k in range(2*t)}
              for i in groups for j in range(2)}
    ground = set.union(*blocks.values())
    order = sorted(ground, key=lambda x: (x[0] >= g+d and x[0] != t, x))

    def rank(xs):
        anchors = [0]*a
        core = set()
        for k, i, _ in xs:
            if k < t:
                anchors[i] += 1
            else:
                core.add(i)
        return min(D, len(xs), sum(min(g, c) for c in anchors) + min(2, len(core)) + d)

    cases = 0
    for keys in subsets(blocks):
        side = set().union(*(blocks[key] for key in keys))
        maximum = cut(rank, ground, side) == D
        assert maximum == all(sum(i == u for u, _ in keys) == 1 for i in groups)
        if not maximum:
            continue
        residual = set()
        children = []
        for shore in [side, ground-side]:
            pool = set()
            for b in blocks.values():
                if b <= shore:
                    local = solve(dual(rank, shore), b, order[::-1])
                    assert local == {x for x in b if x[0] >= g-d}
                    pool.update(local)
            sample = {x for x in sorted(pool) if rng.randrange(2)}
            children.append(sample)
            basis = solve(rank, sample, order)
            cheaper = set()
            for x in order:
                if x in pool and rank(cheaper | {x}) == rank(cheaper):
                    continue
                if x in shore:
                    residual.add(x)
                if x in basis:
                    cheaper.add(x)
        children.append(residual)
        assert solve(rank, residual, order) == solve(rank, ground, order)
        for labels in subsets(groups):
            if not 0 < len(labels) < a:
                continue
            test = {x for x in ground if x[1] in labels}
            assert cut(rank, ground, test) == 1+2*d
            for child in children:
                assert cut(rank, child, test) == 1+2*d
            cases += 1
    print(cases, "maximum split and test combinations passed")


if __name__ == "__main__":
    check()
