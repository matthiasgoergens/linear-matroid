"""Check clipped shadow prices against exact small union ranks.
Each colour has one seat and accepts a specified subset of types.
"""
from itertools import combinations_with_replacement, permutations, product
from collections import Counter


def run(caps, colours, order):
    n = len(caps)
    sets = list(product((0, 1), repeat=n))

    def counts(seats, demand, price):
        def rank(used):
            return min(sum(any(z[i] and c[i] for i in order) for c in seats)
                       + sum(z[i]*price[i] for i in order)
                       + sum(demand[i] for i in used if not z[i]) for z in sets)
        prev = rank([])
        out = [0]*n
        for k, i in enumerate(order):
            r = rank(order[:k+1])
            out[i], prev = r-prev, r
        return out

    answer = counts(colours, caps, [0]*n)
    options = [[None]+[i for i in order if c[i]] for c in colours]
    allocation = next(a for a in product(*options) if
                      [a.count(i) for i in range(n)] == answer)
    total = Counter()
    for keep in product((False, True), repeat=len(colours)):
        seats = [c for c, b in zip(colours, keep) if b]
        pay = [sum(b and i == j for j, b in zip(allocation, keep)) for i in order]
        pay = dict(zip(order, pay))
        for demand in product(*(range(d+1) for d in caps)):
            # Choose the first demand[i] copies. The first answer[i]
            # original copies win. Assign each of these to one colour.
            wins = [min(answer[i], demand[i]) for i in range(n)]
            correction = [wins[i]-pay[i] for i in range(n)]
            assert counts(seats, demand, correction) == wins
            radius = 1
            clipped = [max(-radius, min(radius, t)) for t in correction]
            mid = counts(seats, demand, clipped)
            low = counts(seats, demand, [-radius]*n)
            high = counts(seats, demand, [radius]*n)
            assert all(low[i] <= mid[i] <= high[i] for i in order)
            assert sum(high)-sum(low) <= 2*n*radius
            err = sum(abs(a-b) for a, b in zip(mid, wins))
            assert err <= sum(abs(a-b) for a, b in zip(correction, clipped))
            total['cases'] += 1
            total['positive error'] += err > 0
    return total


if __name__ == '__main__':
    total = Counter()
    for colours in combinations_with_replacement([(1, 0), (0, 1), (1, 1)], 4):
        for caps in product((1, 2, 3), repeat=2):
            for order in permutations(range(2)):
                total.update(run(caps, colours, order))
    print(dict(total))
