"""Exhaust all ideal witnesses and reverse choices on five binary columns."""
from itertools import combinations, permutations

weight = dict(b=1, c=2, d=4, e=6, f=3)
public = [('e', 'b'), ('d', 'c')]
p = 'febdc'
G = set('bcd')


def span(items):
    values = {0}
    for x in items:
        values |= {v ^ weight[x] for v in values}
    return values


def greedy(order):
    return {x for i, x in enumerate(order)
            if weight[x] not in span(order[:i])}


def valid(order):
    return all(order.index(x) < order.index(y) for x, y in public)


def possible(x, y):
    rest = set(p) - {x, y}
    for k in range(len(rest) + 1):
        for items in combinations(rest, k):
            before = set(items)
            if any(j in before | {x, y} and i not in before for i, j in public):
                continue
            values = span(before)
            if weight[x] not in values and weight[x] ^ weight[y] in values:
                return True
    return False


cell = [q for q in permutations(p) if valid(q) and greedy(q) == G]
assert cell and valid(p)
H = greedy(p)
assert H == set('bef')
forced = {(y, x) for y in G for x in H if p.index(x) < p.index(y)
          and all(q.index(y) < q.index(x) for q in cell)}
partners = {(y, x) for y, x in forced if possible(y, x)}
assert {('d', 'b'), ('c', 'e'), ('d', 'f')} <= partners


def runs(i, selected):
    if i < 0:
        yield ()
        return
    x = p[i]
    if x not in H:
        yield from runs(i - 1, selected)
        return
    for y in G - selected:
        if (y != x if x in G else (y, x) not in forced):
            continue
        if weight[y] in span(selected | set(p[:i])):
            continue
        for tail in runs(i - 1, selected | {y}):
            yield ((y, x),) + tail


paths = list(runs(len(p) - 1, set()))
assert paths == [(('b', 'b'), ('d', 'e'), ('c', 'f'))]
assert ('d', 'e') not in partners and ('c', 'f') not in partners
print('Partners:', sorted(partners), 'Reverse paths:', paths)
