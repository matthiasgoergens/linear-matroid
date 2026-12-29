"""Exact small checks for BLOCK_FIT. Scale every count by 2m."""
from itertools import combinations_with_replacement, permutations, product


def check(rows):
    n = 4
    E = range(n)
    masks = range(1 << n)
    incident = [[j for j, row in enumerate(rows) if x in row] for x in E]

    # Supply the same region family before seeing any weights.
    regions = set()
    histograms = {}
    for perm in permutations(range(2 * len(rows))):
        owner = tuple(next(j for j in perm if j // 2 in incident[x]) for x in E)
        h = tuple(owner.count(j) for j in range(len(perm)))
        assert histograms.setdefault(h, owner) == owner
        regions.add(sum(1 << x for x in E if owner[x] % 2))

    cuts = {tuple(min(c[j] for j in incident[x]) for x in E)
            for c in product(range(n + 1), repeat=len(rows))}
    assert {sum(1 << x for x in E if a[x] > b[x])
            for a in cuts for b in cuts} == regions

    # Half marginals. Check the pathwise inequality even on non-bases.
    def count(A, U):
        return (U & A).bit_count()

    D = [max(abs(2 * count(G, U) - U.bit_count()) for U in regions)
         for G in masks]
    total = 0
    for order in permutations(E):
        pos = [order.index(x) + 1 for x in E]

        def classify(c):
            return sum(1 << x for x in E if pos[x] <= c[x])

        feasible = {classify(c) for c in cuts}
        error = [min((G ^ A).bit_count() for A in feasible) for G in masks]
        for a, c in product(cuts, repeat=2):
            A, C = classify(a), classify(c)
            U = sum(1 << x for x in E if a[x] > c[x])
            V = sum(1 << x for x in E if c[x] > a[x])
            assert (A ^ C).bit_count() == (count(A, U) - count(C, U)
                                          + count(C, V) - count(A, V))
        for sample in combinations_with_replacement(E, 4):
            m = len(sample)
            seen = sum(1 << x for x in set(sample))
            # Local sorts and local thresholds only.
            prefixes = [[0] + sorted({pos[x] for x in sample if x in row})
                        for row in rows]
            choices = {classify([min(c[j] for j in incident[x]) for x in E])
                       for c in product(*prefixes)}
            assert choices <= feasible
            assert {A & seen for A in choices} == {A & seen for A in feasible}
            trained = [n * sum((A >> x) & 1 for x in sample) for A in masks]
            Z = max(abs(trained[A & U] - m * count(A, U))
                    for A in feasible for U in regions)

            def loss(A):
                return max(abs(2 * trained[A & U] - m * U.bit_count())
                           for U in regions)

            best = min(map(loss, choices))
            for A in choices:
                if loss(A) != best:
                    continue
                for G in masks:
                    misses = (A ^ G).bit_count()
                    assert m * misses <= 2 * m * D[G] + 5 * m * error[G] + 4 * Z
                    total += 1
            # Perfect target counts on a full sample must recover
            # every realisable mask uniquely, even with crossing rows.
            if len(set(sample)) == n:
                assert len({tuple(trained[A & U] for U in regions)
                            for A in choices}) == len(feasible)
    return total


if __name__ == '__main__':
    for family in [((0, 1), (2, 3), (0, 2), (1, 3)),
                   ((0, 1, 2), (1, 2, 3), (0, 3))]:
        print(family, check(family))
