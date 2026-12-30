"""Exhaust the quotient chains from all four labelled 3-bit binary columns."""
from itertools import chain, permutations, product


def ranks(columns, bits):
    """Ranks indexed by subset masks after keeping the low bits."""
    spans = [{0}]
    for col in columns:
        v = col & ((1 << bits) - 1)
        spans += [s | {x ^ v for x in s} for s in spans]
    return [len(s).bit_length() - 1 for s in spans]


def dense(rank):
    costs = [2 * r - a.bit_count() for a, r in enumerate(rank)]
    best = min(costs)
    p = 0
    for a, cost in enumerate(costs):
        if cost == best:
            p |= a
    assert costs[p] == best
    return p


def greedy(rank, order):
    prefix = winners = 0
    for x in order:
        if rank[prefix | x] > rank[prefix]:
            winners |= x
        prefix |= x
    return winners


def check(columns, k):
    n = len(columns)
    bits = tuple(1 << i for i in range(n))
    full = (1 << n) - 1
    masks = range(1 << n)
    rows = [[a.bit_count() for a in masks]]
    rows.extend(ranks(columns, d) for d in range(k, -1, -1))
    ps = [dense(r) for r in rows]
    assert ps[0] == 0 and ps[-1] == full
    assert all(a & ~b == 0 for a, b in zip(ps, ps[1:]))

    levels = list(zip(rows[1:-1], ps[1:-1]))
    z = [sum(not p & x for _, p in levels) for x in bits]
    radius = sum(n - p.bit_count() - r[full] + 2*r[p] for r, p in levels)
    answers = {}
    for order in permutations(bits):
        wins = [greedy(r, order) for r, _ in levels]
        assert all(b & ~a == 0 for a, b in zip(wins, wins[1:]))
        f = [sum(bool(w & x) for w in wins) for x in bits]
        distance = sum(abs(a - b) for a, b in zip(z, f))
        answers[order] = wins, distance
    assert max(d for _, d in answers.values()) == radius, columns

    choices = []
    for a, b, p, q in zip(rows, rows[1:], ps, ps[1:]):
        layer = q ^ p
        options = [s for s in masks if not s & ~layer
                   and a[p | s] == a[p] + s.bit_count()
                   and b[p | s] == b[q]]
        assert options, (columns, layer)
        # In these small instances a fair coin between two complementary
        # options suffices for half marginals. No such pair is assumed in general.
        assert any((layer ^ s) in options for s in options)
        choices.append(options)

    def orders(s):
        return permutations(x for x in bits if x & s)

    tested = cases = 0
    for parts in product(*choices):
        selected = sum(parts)  # Layers are disjoint.
        cases += 1
        for chunks in product(*map(orders, (*parts, full ^ selected))):
            order = tuple(chain.from_iterable(chunks))
            wins, distance = answers[order]
            assert distance == radius, (columns, parts, order)
            for w, (r, p) in zip(wins, levels):
                assert not selected & ~p & ~w
                assert not w & p & ~selected
                assert (w & p).bit_count() == r[p]
            tested += 1
    return len(answers), cases, tested


if __name__ == '__main__':
    k, n = 3, 4
    totals = [check(cols, k) for cols in product(range(1 << k), repeat=n)]
    orders, choices, witnesses = map(sum, zip(*totals))
    print(f'{len(totals)} matrices, {orders} orders, {choices} layer selections, '
          f'{witnesses} witness orders')
