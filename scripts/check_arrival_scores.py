"""Check the reference-basis graph and random tied arrival sweeps."""
from random import Random
from check_parallel_split import scan
from check_tight_lift import E, bits, matroids, orders, sets
from check_parallel_scores import squares, close, prefixes


def component(edges, start, threshold):
    found = {start}
    while True:
        n = len(found)
        for a, b, w in edges:
            if w >= threshold and (a in found or b in found):
                found.update((a, b))
        if len(found) == n:
            return found


def reference():
    count = 0
    enlarged = 0
    for bases in matroids():
        r = [max((a & b).bit_count() for b in bases) for a in sets]
        sq = list(squares(r))
        masks = {y: close({(x, a): int(x == y) for x in bits for a in sets}, sq)
                 for y in bits}
        for base in bases:
            # Outsiders are permanent hubs with separate arrival leaves.
            arcs = [(b, -x) for b in bits if b & base for x in bits
                    if not x & base and (base ^ b ^ x) in bases]
            arcs += [(x, -x) for x in bits if not x & base]
            for order in orders:
                p = prefixes(order)
                g = scan(r, order)
                edges = [(a, b, order.index(a)) for a, b in arcs]
                parts = {x: component(edges, x, order.index(x)) & set(bits) for x in bits}
                for x in bits:
                    least = {y for y in bits if masks[y][x, p[x]]}
                    assert least <= parts[x]
                    if base == g:
                        assert least == parts[x]
                    enlarged += int(least != parts[x])
                for b in bits:
                    for x in bits:
                        if b & g and not x & g and (g ^ b ^ x) in bases:
                            assert parts[x] <= parts[b]
                            window = [(u, -v, 1) for u, v in arcs
                                      if u & base and order.index(u) >= order.index(b)
                                      and order.index(-v) <= order.index(x)]
                            assert x in component(window, b, 1)
                count += 1
    print(count, 'matroid, reference basis and order triples,', enlarged, 'strict enlargements')


def classify(edges, marks, k):
    # Tree rerooting by the largest bottleneck to a marked vertex.
    adj = {x: [] for x in marks}
    for a, b, w in edges:
        adj[a].append((b, w))
        adj[b].append((a, w))
    parent, order = {}, []
    for x in marks:
        if x in parent:
            continue
        stack = [x]
        parent[x] = None
        while stack:
            y = stack.pop()
            order.append(y)
            for z, w in adj[y]:
                if z != parent[y]:
                    parent[z] = y
                    stack.append(z)
    d = {x: float('inf') if marks[x] >= k else -1 for x in marks}
    for y in reversed(order):
        for z, w in adj[y]:
            if z == parent[y]:
                d[z] = max(d[z], min(w, d[y]))
    for y in order:
        for z, w in adj[y]:
            if z != parent[y]:
                d[z] = max(d[z], min(w, d[y]))
    return [d[a] >= w for a, b, w in edges]


def solve(edges, marks, rng):
    if not edges:
        return []
    a, _, w = rng.choice(edges)
    pivot = max(marks[i] for i in component(edges, a, w))
    ge = classify(edges, marks, pivot)
    gt = classify(edges, marks, pivot+1)
    low = [e for e, h in zip(edges, ge) if not h]
    rest = [e for e, h in zip(edges, gt) if not h]
    rep = {x: min(component(rest, x, 0)) for x in marks}
    high = [(rep[u], rep[v], t) for (u, v, t), h in zip(edges, gt) if h]
    merged = {v: max(marks[x] for x in marks if rep[x] == v) for v in set(rep.values())}
    l = iter(solve(low, marks, rng))
    h = iter(solve(high, merged, rng))
    return [next(h) if t else pivot if g else next(l) for g, t in zip(ge, gt)]


def verify(edges, marks, proposed):
    # Scan by proposed value. The dictionary stores minimum swept weight
    # and maximum mark per component. None of the proposals is trusted.
    rep = {v: v for v in marks}
    best = marks.copy()
    low = dict.fromkeys(marks, float("inf"))
    for k in sorted(set(proposed)):
        batch = [(rep[x], rep[y], w) for (x, y, w), s in zip(edges, proposed) if s == k]
        active = {v for x, y, w in batch for v in (x, y)}
        if any(best[v] > k for v in active):
            return False
        if any(min(low[x], low[y]) <= w for x, y, w in batch):
            return False
        if not all(classify(batch, {v: best[v] for v in active}, k)):
            return False
        for x, y, w in batch:
            a, b = rep[x], rep[y]
            best[a] = max(best[a], best[b])
            low[a] = min(w, low[a], low[b])
            rep = {v: a if z == b else z for v, z in rep.items()}
    return True


def forests():
    rng = Random(71017)
    for _ in range(1500):
        n = rng.randrange(2, 46)
        marks = {x: rng.randrange(10) for x in range(n)}
        edges = [(i, rng.randrange(i), rng.randrange(9)) for i in range(1, n)
                 if rng.random() < .95]
        expected = [max(marks[x] for x in component(edges, a, w)) for a, _, w in edges]
        assert solve(edges, marks, rng) == expected
        assert verify(edges, marks, expected)
        if expected:
            wrong = expected.copy()
            i = rng.randrange(len(wrong))
            wrong[i] = (wrong[i] + rng.randrange(1, 10)) % 10
            assert not verify(edges, marks, wrong)
            guess = [rng.randrange(10) for _ in expected]
            assert verify(edges, marks, guess) == (guess == expected)
    print('1500 tied forest sweeps passed')


if __name__ == '__main__':
    reference()
    forests()
