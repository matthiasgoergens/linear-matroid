"""Check capacitated path-cover cuts on every 3 by 3 and 4 by 4 graph."""

from itertools import product


def check(r):
    # Each column occupies r bits, indexed by rows.
    graphs = range(1 << (r * r))
    rows = range(1 << r)
    columns = [((1 << r) - 1) << (x * r) for x in range(r)]
    row_masks = [sum(1 << (x * r + i) for x in range(r)) for i in range(r)]
    degree = [max((g & m).bit_count() for m in columns + row_masks)
              for g in graphs]
    matchings = [g for g in graphs if degree[g] <= 1]
    decomposed = {0}
    for k in range(1, 4):
        # Enumerate all disjoint unions independently of endpoint capacities.
        decomposed = {g | m for g, m in product(decomposed, matchings)
                      if not g & m}
        feasible = {g for g in graphs if degree[g] <= k}
        assert decomposed == feasible, (k, decomposed ^ feasible)

        # Maximize size over all subgraphs by allowing each edge to be removed.
        optimum = [g.bit_count() if g in feasible else 0 for g in graphs]
        for bit in range(r * r):
            edge = 1 << bit
            for g in graphs:
                if g & edge:
                    optimum[g] = max(optimum[g], optimum[g ^ edge])

        for g in graphs:
            cuts = []
            for s in rows:
                d = [((g >> (x * r)) & s).bit_count() for x in range(r)]
                cut = k * s.bit_count() - sum(min(k, c) for c in d)
                cuts.append(cut)
                if k == 3:
                    # The normalized cut is a lower bound even for this same
                    # set of rows. No need to optimize actual profit again.
                    profit = s.bit_count() - sum(c >= 3 for c in d)
                    assert cut <= k * profit, (g, s, cut, profit)
            assert max(cuts) == k * r - optimum[g], (k, g, cuts, optimum[g])
    print(f'{r}x{r} passed {3 * len(graphs)} graph/capacity cases '
          f'and {len(graphs) * len(rows)} profit checks')


if __name__ == '__main__':
    check(3)
    check(4)
