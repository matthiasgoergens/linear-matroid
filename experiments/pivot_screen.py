"""Binary checks for PIVOT_SCREEN.md. Sorting here is an oracle, not the fast solver."""
from itertools import permutations
from random import Random


def greedy(vectors, weight, reverse=False):
    pivots = {}
    answer = set()
    for x in sorted(vectors, key=weight, reverse=reverse):
        v = vectors[x]
        while v:
            p = v.bit_length()
            if p not in pivots:
                pivots[p] = v
                answer.add(x)
                break
            v ^= pivots[p]
    return answer


def transpose(rows, columns):
    return {y: {x for x in rows if y in rows[x]} for y in columns}


def optimum(rows, columns, weight):
    unit = {x: 1 << i for i, x in enumerate(rows)}
    vectors = {y: sum(unit[x] for x in support)
               for y, support in transpose(rows, columns).items()}
    return greedy(unit | vectors, weight)


def promise(rows, gained, lost, weight):
    return all(len({y for y in adj & gained if x in lost or weight(y) < weight(x)}) <= 2
               for x, adj in rows.items())


def plan(rows, cols, weight, pairs=None):
    # Compute the certificates without access to the optimal answer.
    target = {x: min(adj | {x}, key=weight) for x, adj in rows.items()}
    maxima = {max(adj | {y}, key=weight) for y, adj in transpose(rows, cols).items()}
    batch = {target[x]: x for x in rows if x in maxima}
    common = {x for x in rows if x == target[x]}
    known = set(target.values()) & cols
    if pairs is None:
        pairs = []
        for y in sorted(known):
            group = [x for x in rows if target[x] == y]
            pairs.extend(zip(group[::2], group[1::2]))
    witnesses = set()
    for a, b in pairs:
        assert target[a] == target[b]
        v = min((rows[a] ^ rows[b]) | {a, b}, key=weight)
        if v in rows:
            common.add(v)
        else:
            known.add(v)
            witnesses.add(a if v in rows[a] else b)
    # Dual projection. Keep the coordinate labels as competitors.
    unit = {y: 1 << i for i, y in enumerate(known)}
    vec = {x: sum(unit[y] for y in rows[x] & known) for x in witnesses}
    keep = greedy(unit | vec, weight, reverse=True)
    return batch, common | (witnesses - keep), known, witnesses


def update(rows, cols, weight, batch, fixed, gone):
    rows = {x: set(adj) for x, adj in rows.items() if x not in fixed}
    cols = cols - gone
    for adj in rows.values():
        adj.difference_update(gone)
    for y in sorted(batch, key=weight):
        x = batch[y]
        assert min(rows[x] | {x}, key=weight) == y
        support = rows.pop(x)
        cols.remove(y)
        for adj in rows.values():
            if y in adj:
                adj.symmetric_difference_update(support)
    return rows, cols


def check(rows, cols, w):
    G = optimum(rows, cols, w)
    dual = transpose(rows, cols)
    rev = lambda x: -w(x)
    X, Y = rows.keys() - G, cols & G
    if not (promise(rows, Y, X, w) and promise(dual, X, Y, rev)):
        return None
    copies = [(rows, cols, w, X, Y), (dual, set(rows), rev, Y, X)]
    rounds = 0
    while True:
        plans = []
        for r, c, price, lost, gained in copies:
            assert promise(r, gained, lost, price)
            assert optimum(r, c, price) == (r.keys() - lost) | gained
            batch, fixed, _, _ = plan(r, c, price)
            assert fixed.isdisjoint(lost)
            assert set(batch) <= gained and set(batch.values()) <= lost
            assert 4 * len(batch) >= len(lost)
            assert 2 * len(r.keys() - lost - fixed) <= len(r.keys() - lost) + 4 * len(lost)
            plans.append((batch, fixed))
        if any(not b for b, _ in plans):
            return rounds
        for i, (r, c, price, lost, gained) in enumerate(copies):
            batch, fixed = plans[i]
            r, c = update(r, c, price, batch, fixed, plans[1-i][1])
            copies[i] = r, c, price, lost - set(batch.values()), gained - set(batch)
        rounds += 1


def counterexample():
    y1, y2, y3, p, q, x, a, b, d = range(9)
    rows = {d: {y1,y3}, b: {y2}, x: {y1,y2}, a: {y1,y2,y3}, p: {y1}, q: {y1}}
    cols = {y1,y2,y3}
    assert optimum(rows, cols, int) == cols | {a,p,q}
    _, fixed, known, W = plan(rows, cols, int, [(x,p),(a,q)])
    assert known == {y1,y2} and W == {x,a} and x in fixed


if __name__ == '__main__':
    counterexample()
    stats = {}
    def record(t):
        stats[t] = stats.get(t, 0) + 1

    for mask in range(64):
        R = {i: {3+j for j in range(2) if mask >> (2*i+j) & 1} for i in range(3)}
        for order in permutations(range(5)):
            record(check(R, {3,4}, order.__getitem__))
    rng = Random(971)
    for _ in range(5000):
        n = rng.randrange(6, 41)
        rank = rng.randrange(1, n)
        C = set(range(rank, n))
        density = rng.choice([0.08, 0.2, 0.5])
        R = {i: {j for j in C if rng.random() < density} for i in range(rank)}
        record(check(R, C, rng.sample(range(n), n).__getitem__))
    print('Completed pivot rounds (None means outside promise):', stats)
    # Nested price levels with every pair of columns represented by a common row.
    for level in range(2, 7):
        k = 2**level - 1
        C = set(range(1, k+1))
        R = {-i: {i, i-1} & C for i in C}
        for i in sorted(C):
            for j in range(1, i):
                R[len(R)+1] = {i,j}
        def key(x):
            if x > k:
                return x
            v = abs(x) & -abs(x)
            return (1 if x < 0 else -1) * (10**7 - 1000*v + abs(x))
        depth = check(R, C, key)
        assert depth == level, (level, depth)
        print('Dense attachments:', k, 'columns,', len(R), 'rows,', depth, 'rounds')
