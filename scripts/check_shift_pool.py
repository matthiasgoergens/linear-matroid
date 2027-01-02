"""Verify the direction construction using ordinary binary greedy on both completions."""
from itertools import product
from random import Random
from check_boundary import greedy


def represent(rows, outgoing):
    y = {a: i for i, a in enumerate(rows)}
    m = len(rows)
    edges = [e for block in outgoing.values() for e in block]
    d = len(edges)
    z = list(range(m, d))
    cols = {i: 1 << i for i in range(d)}
    cols.update({(a, b): 1 << y[a] for a, b in edges})
    for i, e in zip(z, (e for e in edges if e[0] != e[1])):
        cols[e] ^= 1 << i
        cols[e[1], e[1]] ^= 1 << i
    assert len(greedy(cols, [], edges)) == d
    return edges, z, cols


def check(t, q, width, height, rng):
    rows = list(product(*([range(width)] * t + [range(height)])))
    m = len(rows)
    y = {a: i for i, a in enumerate(rows)}
    directions = list(product(range(1, q+1), repeat=t))
    outgoing = {a: [(a, a)] for a in rows}
    groups = {}
    for v in directions:
        shift = v + (1+t*q*q-sum(x*x for x in v),)
        groups[v] = {}
        for a in rows:
            b = tuple(x+h for x, h in zip(a, shift))
            if b in y:
                outgoing[a].append((a, b))
                groups[v][a] = (a, b)
    edges, z, cols = represent(rows, outgoing)
    d = len(edges)
    trials = 0
    for v, active in groups.items():
        def score(a):
            return a[-1] + 2*sum(i*j for i, j in zip(v, a))

        order = sorted(rows, key=score, reverse=True)
        base = []
        for a in order:
            base.append(y[a])
            if a in active:
                base.append(active[a])
            base.extend(e for e in outgoing[a] if e != active.get(a))
        positions = {x: i for i, x in enumerate(base)}
        s = len(active)
        masks = range(1 << s) if s <= 12 else [0, (1 << s)-1] + [
            rng.getrandbits(s) for _ in range(32)]
        for mask in masks:
            scan = base.copy()
            flips = set()
            for i, a in enumerate(active):
                if mask >> i & 1:
                    j = positions[y[a]]
                    assert scan[j+1] == active[a]
                    scan[j], scan[j+1] = scan[j+1], scan[j]
                    flips.add(active[a])
            first = greedy(cols, [], z + scan)
            last = greedy(cols, [], scan + z)
            assert first.intersection(edges) == flips
            assert last.difference(edges) == {y[a] for a in rows if active.get(a) not in flips}
            trials += 1
    print(f'{m=} {d=} directions={len(groups)} sizes={[len(g) for g in groups.values()]} {trials=}')


if __name__ == '__main__':
    rng = Random(101)
    for args in [(1, 1, 5, 4), (1, 2, 4, 6), (2, 2, 5, 12), (2, 3, 8, 30)]:
        check(*args, rng)
