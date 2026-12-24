"""Small-instance rank and transcript checks for TREE_ESCAPE.md."""
from itertools import product
from random import Random


def greedy(order, columns):
    basis = {}
    for label in order:
        column = columns[label]
        while column:
            bit = column.bit_length()
            if bit not in basis:
                basis[bit] = column
                yield label
                break
            column ^= basis[bit]


def check(t):
    words = list(product(range(t), repeat=t))
    prefixes = [p for i in range(t) for p in product(range(t), repeat=i)]
    axes = list(reversed(range(t)))
    units = {p: 1 << i for i, p in enumerate(words)}
    targets = {p: p.index(0) for p in words if p.count(0) == 1}
    markers = [('z', p) for p in prefixes] + [('u', j) for j in axes]
    mates = [('mate', m) for m in markers]
    columns = {('z', p): v for p, v in units.items()}
    for i, m in enumerate(markers, len(words)):
        columns[m] = columns['mate', m] = 1 << i

    def line(p, j):
        return [p[:j] + (a,) + p[j+1:] for a in range(t)]

    for p in words:
        columns['b', p] = (sum(units[q] for q in line(p, targets[p]))
                           if p in targets else units[p])
    order = [('z', p) for p in prefixes + words]
    edges = [(('z', p[:-1]), ('z', p)) for p in prefixes + words if p]
    for j in axes:
        for p, axis in targets.items():
            if j == axis:
                x = ('b', p)
                order.append(x)
                edges.append((('z', p[:j]), x))
                if j+1 < t:
                    edges.append((('u', j+1), x))
        order.append(('u', j))
        if j:
            edges.append((('u', j), ('u', j-1)))
    padding = [('b', p) for p in words if p not in targets] + mates
    order.extend(padding)
    edges += [(('u', 0), y) for y in padding]
    pos = {x: i for i, x in enumerate(order)}
    assert len(order) == len(pos) == len(columns)
    assert all(pos[x] < pos[y] for x, y in edges)
    first = {('z', p) for p in words} | set(markers)
    assert set(greedy(order, columns)) == first
    second = set(columns) - first
    assert set(greedy(second, columns)) == second

    rng = Random(t)
    for m in (0, t, t*t, len(order)):
        out = {x: [] for x in order}
        extra = [sorted(rng.sample(order, 2), key=pos.get) for _ in range(m)]
        for a, b in edges + extra:
            out[a].append(b)
        reach = {}
        for x in reversed(order):
            reach[x] = {x}.union(*(reach[y] for y in out[x]))
        for j in axes:
            touched = {w[:j+1] for (tag, w), _ in extra
                       if tag in ('z', 'b') and
                       (len(w) if tag == 'z' else targets.get(w, 0)) >= j+1}
            assert len(touched) <= m
            for p, axis in targets.items():
                if axis != j:
                    continue
                x = ('b', p)
                used = set()
                for q in line(p, j):
                    w = q[:j+1]
                    forbidden = reach['z', w] | reach['u', j]
                    if m == 0:
                        assert x not in forbidden
                        assert all(y in forbidden or y == x or not (v & units[q])
                                   for y, v in columns.items())
                    if w not in touched:
                        assert x not in forbidden
                        cheap = {y for y in forbidden if pos[y] < pos[x]}
                        assert not used.intersection(cheap)
                        used.update(cheap)
    print(f't={t} labels={len(order)} targets={len(targets)} edges={len(edges)} OK')


if __name__ == '__main__':
    for arity in (2, 3, 4):
        check(arity)
