"""Recompute the ternary example, rank table and answer-cell matchings."""
from itertools import permutations
from pathlib import Path

COLUMNS = [
    (1, 0, 0, 0), (0, 1, 0, 0), (1, 2, 0, 0), (0, 0, 1, 0),
    (1, 1, 1, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 1, 2, 1),
]
P = [(0, 1), (2, 3), (4, 5), (5, 6)]
A = P + [(4, 0), (7, 0), (7, 2)]


def rank(mask):
    span = {(0, 0, 0, 0)}
    for i, v in enumerate(COLUMNS):
        if mask >> i & 1:
            span = {tuple((x + t * y) % 3 for x, y in zip(u, v))
                    for u in span for t in range(3)}
    return [1, 3, 9, 27, 81].index(len(span))


def run():
    ranks = [rank(m) for m in range(256)]
    source = Path(__file__).resolve().parents[1] / 'LinearMatroid' / 'PartialHall.lean'
    packed = int(source.read_text().split('def table : Nat :=')[1].split()[0])
    assert sum(r << (3 * m) for m, r in enumerate(ranks)) == packed

    def legal(order, comparisons):
        return all(order.index(a) < order.index(b) for a, b in comparisons)

    def greedy(order):
        mask = 0
        answer = set()
        for x in order:
            new = mask | (1 << x)
            if ranks[new] > ranks[mask]:
                answer.add(x)
            mask = new
        return frozenset(answer)

    orders = {p: greedy(p) for p in permutations(range(8)) if legal(p, P)}
    possible = set()
    for p, g in orders.items():
        for i in range(7):
            q = p[:i] + p[i:i+2][::-1] + p[i+2:]
            if q in orders and orders[q] != g:
                possible.add((p[i], p[i+1]))

    h = orders[tuple(range(8))]
    assert h == {0, 1, 3, 6}

    def partners(y, family):
        return {x for x in h if x < y and (x, y) in possible and
                all(p.index(y) < p.index(x) for p in family)}

    partial = [p for p in orders if legal(p, A)]
    assert len(partial) == 252
    assert all({4, 7} <= orders[p] for p in partial)
    assert partners(4, partial) == partners(7, partial) == {0}
    answers = {orders[p] for p in partial}
    assert len(answers) == 6
    for g in answers:
        cell = [p for p in orders if orders[p] == g]
        losing = sorted(g - h)
        assert any(all(x in partners(y, cell) for y, x in zip(losing, xs))
                   for xs in permutations(h, len(losing)))
    print('All ranks agree. Partial certificate fails. All six full cells match.')


if __name__ == '__main__':
    run()
