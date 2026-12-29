"""Test common restoration and hidden seed recovery over binary matroids."""
from itertools import combinations, permutations, product


def subsets(items):
    seq = sorted(items)
    return [frozenset(x) for k in range(len(seq)+1) for x in combinations(seq, k)]


def greedy(cols, order, contract, keep):
    span, chosen = {0}, set()
    for x in [*contract, *(y for y in order if y in keep - contract)]:
        if cols[x] not in span:
            span |= {a ^ cols[x] for a in span}
            if x not in contract:
                chosen.add(x)
    return chosen


def test(cols, order):
    rows = frozenset([0, 1])
    keys = frozenset(order)
    outside = keys - rows
    rel = {r: greedy(cols, order, rows-r, keys) for r in subsets(rows)}
    for r, free in rel.items():
        # Union over all projections and possible charged lists with
        # this common outstanding set. A state may overpay for hits.
        for debt in subsets(outside):
            union = set()
            for t in subsets(r):
                c = rows - t
                j = rel[t] - rows
                assert j <= free - rows
                assert greedy(cols, order, c | j, t) == rel[t] & t
                for seed in [set(), *({x} for x in outside), j]:
                    hits = set()
                    earlier = set()
                    for x in order:
                        if x in t:
                            earlier.add(x)
                        elif x in outside and greedy(cols, order, c | seed | earlier, {x}):
                            hits.add(x)
                    if seed == j:
                        assert not hits
                    # Charge the minimum necessary set. Adding more can
                    # only shrink the row answer.
                    union |= greedy(cols, order, c | seed | (hits-debt), t)
            assert union <= greedy(cols, order, rows-r, keys-debt)
            assert len(union-free) <= len(debt)


def blind_spot(rank):
    rows = frozenset(range(rank))
    z = (1 << rank) - 1
    cols = [1 << i for i in rows] + [z] + [z ^ (1 << i) for i in range(rank-1)]
    order = [rank]
    for i in range(rank-1):
        order.extend([i, rank+i+1])
    order.append(rank-1)
    for t in subsets(rows):
        c, earlier, hits = rows-t, set(), set()
        for x in order:
            if x in t:
                earlier.add(x)
            elif x not in rows and greedy(cols, order, c | earlier, {x}):
                hits.add(x)
        assert not greedy(cols, order, c | hits, t)
        assert len(greedy(cols, order, c | {rank}, t)) == max(0, len(t)-1)


if __name__ == '__main__':
    count = 0
    for extra in product(range(4), repeat=2):
        for order in permutations(range(4)):
            test((1, 2)+extra, order)
            count += 1
    for rank in range(2, 9):
        blind_spot(rank)
    print(count, "binary representation/order pairs and ranks 2 through 8 passed")
