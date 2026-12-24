"""Check witness runs on random binary minors and a family attaining the bound."""
from random import Random
from check_boundary import greedy


def random_trace(cols, rng):
    active = set(range(len(cols)))
    fixed = set()
    trace = []
    for _ in range(rng.randint(1, len(cols))):
        # A fresh random basis at every step, unrelated to the weight order.
        basis = greedy(cols, fixed, rng.sample(sorted(active), len(active)))
        x = rng.choice(sorted(active))
        win = x in basis
        if win:
            witness = {x} | {z for z in active - basis
                             if greedy(cols, fixed | (basis - {x}), [z])}
            fixed.add(x)
        else:
            witness = {x} | {z for z in basis
                             if greedy(cols, fixed | (basis - {z}), [x])}
        trace.append((win, x, witness))
        active.remove(x)
    return trace


def failures(cols, order, trace):
    active, fixed = set(order), set()
    edges = set()
    for win, x, witness in trace:
        assert x in witness and witness <= active

        def rank(items):
            return len(greedy(cols, fixed, items))

        # Check minimality directly in the current quotient. For a cocircuit,
        # the complement is a hyperplane with every omitted column outside it.
        if win:
            r = rank(active)
            assert rank(active - witness) == r - 1
            assert all(rank((active - witness) | {y}) == r for y in witness)
        else:
            assert rank(witness) == len(witness) - 1
            assert all(rank(witness - {y}) == len(witness) - 1 for y in witness)
        for y in witness - {x}:
            if (order.index(y) < order.index(x)) == win:
                edges.add((x, y))
        if win:
            fixed.add(x)
        active.remove(x)
    return edges


def check(cols, order, trace, cover):
    truth = greedy(cols, (), order)
    predicted = {x for win, x, _ in trace if win}
    fixed = set(cover)
    cost = 0
    for win, x, witness in trace:
        if x in cover:
            contract = win
            targets = {x}
        else:
            contract = not win
            targets = witness & cover
        if contract:
            fixed.update(targets)
        else:
            cost += len(fixed & targets)
            fixed.difference_update(targets)
    errors = len(predicted - truth)
    assert errors <= len(predicted & cover) + cost, (cols, order, trace, cover)
    return errors, cost


def fan(m):
    # Label 0 is h. Winners are indexed 1..m and losers m+1..2m.
    cols = [1] + [1 << i for i in range(1, m+1)]
    cols += [v ^ 1 for v in cols[1:]]
    order = list(range(m+1, 2*m+1)) + list(range(m+1))
    trace = []
    for i in range(1, m+1):
        trace.append((True, i, {0, *range(i, m+1)}))
        trace.append((False, m+i, {0, m+i}))
    assert failures(cols, order, trace) == {(x, 0) for x in range(1, 2*m+1)}
    assert check(cols, order, trace, {0}) == (m, m)


if __name__ == '__main__':
    for m in range(1, 33):
        fan(m)
    print('Fan sizes 1..32 attain equality with a one-label cover')
    rng = Random(7283)
    cases = 0
    for _ in range(3000):
        n = rng.randint(2, 9)
        limit = 1 << rng.randint(1, n)
        cols = [rng.randrange(limit) for _ in range(n)]
        order = rng.sample(range(n), n)
        trace = random_trace(cols, rng)
        edges = failures(cols, order, trace)
        for mask in range(1 << n):
            cover = {i for i in range(n) if mask >> i & 1}
            if all(x in cover or y in cover for x, y in edges):
                check(cols, order, trace, cover)
                cases += 1
    print('3000 random traces, all', cases, 'valid covers')
