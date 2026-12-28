"""Exact fresh-ticket and original thinning bills via exhaustive rank scans."""
from check_batch_repair import scan, vamos
from check_circuit_birth import binary
from check_mixed_fibres import graph, subsets


def check(rank, order, rows):
    n = len(order)
    ground = frozenset(order)
    outside = ground - rows

    def greedy(fixed, live):
        return scan(rank, fixed, [x for x in order if x in live])

    # All corner answers, including every forced one-label insertion.
    masks = list(subsets(ground))
    winners = {s: greedy(rows-s, s) for s in masks}
    surprises = {s: (s & rows) ^ winners[s] for s in masks}
    potential = {s: frozenset(i for i in ground if i in surprises[s | {i}])
                 for s in masks}
    scores = {}
    cases = incompatible = 0
    scale = 9**n
    for j in set(surprises.values()):
        adj = graph(rank, order, rows ^ j)
        optional = frozenset(i for i in adj if i not in j and not adj[i] & j)
        forced = ground - j - optional
        wrong_rows, wrong_out = j & rows, j & outside
        bills = {}
        for t in subsets(optional):
            left = j | (t & outside)
            right = j | (t & rows)
            assert surprises[left] == surprises[right] == j
            incompatible += surprises[j | t] != j
            # Separate one-shore pilots. Their surviving row and outsider
            # sets may overlap the tickets charged to the opposite solve.
            kept_rows = potential[left] & rows
            kept_out = potential[right] & outside
            nbr = {v for v in optional if adj[v] & t}
            assert kept_rows | kept_out == j | forced | nbr

            one = rows | left
            two = outside | right
            fixed = (rows - kept_rows) | wrong_out
            live_one = kept_rows | (t & outside)
            live_two = kept_out | (t & rows)
            assert not fixed & live_one
            assert fixed | greedy(fixed, live_one) == winners[one]
            assert greedy(rows-two, live_two) == winners[two]
            paid = len(live_one) + len(live_two)
            assert paid == len(j) + len(forced) + len(nbr) + len(t)

            certified = (surprises[one] & rows) | (surprises[two] & outside)
            survive = (potential[one] & outside) | (potential[two] & rows)
            assert certified <= surprises[ground] <= survive
            remaining = survive - certified
            fixed = (rows - survive) | (certified & outside)
            assert fixed | greedy(fixed, remaining) == winners[ground]
            diagonal = (surprises[one] & outside) | (surprises[two] & rows)
            assert diagonal == j | (t & survive)
            assert len(diagonal) <= len(certified)
            bills[t] = (4*n - 9*paid - 4*len(survive) + 36*len(certified),
                        len(nbr), survive)

        scores[j] = {}
        for q in subsets(optional):
            bill = neighbours = bias = 0
            for t in subsets(q):
                mass = 8**len(q-t) * 9**(n-len(q))
                value, count, survive = bills[t]
                bill += mass*value
                neighbours += mass*count
                bias += mass*(9*len(t & survive) - len(q & survive))
                cases += 1
            assert bias == 0
            # The common -9|S| term will be added on both sides below.
            score = scale*(27*len(j) - 9*len(forced) + 3*len(q)) - 9*neighbours
            assert bill >= score
            scores[j][q] = score

    # Recover the old score by redrawing among all non-surprises.
    # Verify equality of the averages separately within each fibre.
    original, redraw, best = {}, {}, {}
    for s in masks:
        j, d = surprises[s], potential[s]
        z = s-j
        gain = sum(2**len(z-t) * (scale // 3**len(z)) * len(d-potential[j | t])
                   for t in subsets(z))
        mass = 2**(n-len(s))
        old = scale*(3*n - 9*len(s) + 36*len(j) - 12*len(d)) + 9*gain
        original[j] = original.get(j, 0) + mass*old
        baseline = scores[j][ground-d] - 9*scale*len(s)
        redraw[j] = redraw.get(j, 0) + mass*baseline
        optimum = max(scores[j].values()) - 9*scale*len(s)
        best[j] = best.get(j, 0) + mass*optimum
    assert original == redraw
    assert all(best[j] >= original[j] for j in best)
    return cases, incompatible, len(best), sum(best[j] > original[j] for j in best)


if __name__ == '__main__':
    runs = []
    for rank, order in (
        (lambda s: min(2, len(s)), list(range(5))),
        (lambda s: len({0 if x < 2 else x for x in s if x != 4}), list(range(5))),
        (binary([1, 2, 4, 3, 5, 6, 7]), [3, 1, 5, 2, 6, 0, 4]),
        (vamos, [6, 1, 3, 7, 0, 2, 4, 5]),
    ):
        runs.extend(check(rank, order, rows) for rows in subsets(order))
    total, conflicts, fibres, improvements = map(sum, zip(*runs))
    print(total, 'weighted ticket cases,', conflicts, 'incompatible joint tickets,',
          fibres, 'fibres,', improvements, 'strict score improvements')
