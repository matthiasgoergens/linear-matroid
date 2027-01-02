"""Check the seven-label scan obstruction independently of the packed rank table."""
from itertools import permutations
from pathlib import Path

p = 'efgbcad'
r = 'fegbcad'
G = set('abcd')
S = set('abd')
v = dict(zip(p, [11, 9, 5, 2, 4, 1, 8]))


def span(items):
    result = {0}
    for i in items:
        result |= {x ^ v[i] for x in result}
    return result


def greedy(order):
    return {x for i, x in enumerate(order) if v[x] not in span(order[:i])}


def valid(order):
    return order.index('b') < order.index('c')


orders = [q for q in permutations(p) if valid(q) and greedy(q) == G]
assert orders and valid(p) and valid(r) and greedy(p) == greedy(r) == set('efgc')
pred = {x: {i for i in p if all(q.index(i) < q.index(x) for q in orders)}
        for x in p}


def mask(items):
    return sum(1 << p.index(x) for x in items)


assert [mask(pred[x]) for x in p] == [104, 96, 56, 0, 8, 0, 0]
subsets = [{x for i, x in enumerate(p) if m >> i & 1} for m in range(128)]
table = sum((len(span(k)).bit_length() - 1) << (3 * mask(k)) for k in subsets)
source = Path(__file__).resolve().parents[1] / 'LinearMatroid' / 'NestedScans.lean'
assert str(table) in source.read_text()


def trigger(q, k, y):
    assert v[y] not in span(k)
    return next(x for i, x in enumerate(q) if v[y] in span(k | set(q[:i+1])))


def ideal(k):
    return 'c' not in k or 'b' in k


seeds = [k for k in subsets if ideal(k) and len(span(k | S)) == 8 * len(span(k))]
assert seeds == [set(), {'g'}]
for k in seeds:
    assert all(y not in pred[trigger(p, k, y)] for y in S)

prior = set()
for start, y, x in [('', 'b', 'e'), ('bc', 'a', 'g'), ('abc', 'd', 'f')]:
    k = set(start)
    assert prior <= k and ideal(k) and trigger(r, k, y) == x and y in pred[x]
    assert p.index(x) < p.index(y)
    prior = k | {y}
print('Checked all first orders, 128 ranks, two initial seeds and three reordered scans.')
