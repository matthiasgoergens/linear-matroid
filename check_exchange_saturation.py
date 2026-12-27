"""Independent finite checks of the two tests in EXCHANGE_SATURATION.md."""
from itertools import combinations
from random import Random


def check(v, q, pred, example=False):
    p = list(range(len(v)))
    def span(labels):
        values = {0}
        for x in labels:
            values |= {z ^ v[x] for z in values}
        return values

    def greedy(order):
        return {x for i,x in enumerate(order) if v[x] not in span(order[:i])}

    h, g = greedy(p), greedy(q)
    outside = set(p)-h
    assert all(q.index(x) < q.index(y) for y in p for x in pred[y])
    forced = [set(a) for a in pred]
    for y in outside:
        forced[y] |= {x for x in h if v[y] not in span(h-{x})}
    for y in p:
        forced[y] = forced[y].union(*(forced[x] for x in forced[y]))

    pairs = set()
    for i in range(1 << len(p)):
        s = {x for x in p if i >> x & 1}
        if any(not pred[x] <= s for x in s):
            continue
        values = span(s)
        front = [x for x in p if x not in s and pred[x] <= s and v[x] not in values]
        for x,y in combinations(front, 2):
            if v[x] ^ v[y] in values:
                pairs.update([(x,y), (y,x)])

    def covers(todo, free, allowed):
        if not todo:
            return True
        x = min(todo)
        return any(allowed(x,y) and covers(todo-{x}, free-{y}, allowed) for y in free)

    def both(rows, free):
        if not rows:
            return not (g-h) & free
        x = min(rows)
        if x in g and both(rows-{x}, free):
            return True
        return any((x,y) in pairs and x < y and q.index(y) < q.index(x)
                   and (x not in g or y in g) and both(rows-{x}, free-{y})
                   for y in free)

    assert both(h, outside)
    for i in range(1 << len(h)):
        s = {x for j,x in enumerate(sorted(h)) if i >> j & 1}
        last = {y:max((q.index(x) for x in forced[y] & s), default=-1)
                for y in outside}
        a = {y for y in outside if any((x,y) in pairs and q.index(y) < q.index(x)
                                       for x in s)}
        b = {y for y in outside if q.index(y) < last[y]}
        assert covers(s-g, a & b, lambda x,y: (x,y) in pairs and
                      q.index(y) < q.index(x) <= last[y])
        if example and s == {1,4}:
            assert (h,g,a,b) == ({0,1,2,4},{1,2,3,5},{3,5},{5,6})


if __name__ == '__main__':
    check([5,6,12,15,14,13,1], [2,1,5,6,3,0,4],
          [set(),set(),set(),{1},{1},{1,2},{1,2,5}], True)
    rng = Random(38)
    for _ in range(2000):
        n = rng.randrange(2,10)
        q = rng.sample(range(n),n)
        v = rng.choices(range(1 << rng.randrange(1,6)), k=n)
        pred = [{j for j in range(i) if q.index(j)<q.index(i) and rng.random()<0.5}
                for i in range(n)]
        for i in range(n):
            pred[i] = pred[i].union(*(pred[j] for j in pred[i]))
        check(v,q,pred)
    print('Seven-label example and all targets on 2000 random binary instances passed')
