"""Check the projected class scan, transfer to subreleases and the
simultaneous branching algorithm using exact rational weights."""
from fractions import Fraction as F
from itertools import permutations, product
from random import Random
from check_gap_replay import span, subsets

rng = Random(125)


def check(cols, r, order, scan):
    rows = set(range(r))
    out = set(scan)
    prev = {x: set(order[:order.index(x)]) for x in order}
    bill, upper = {}, {}
    changed = 0
    for t in subsets(rows):
        fixed = rows - t
        good = {x for x in t | out if cols[x] not in span(cols, fixed | prev[x])}
        w, j = good & t, good & out
        upper[t] = (len({cols[x] & sum(1 << i for i in t)
                         for x in prev[max(j, key=order.index)] & out} - {0})
                    if j else 0)
        if not j:
            bill[t] = 0
            continue
        mask = sum(1 << i for i in t-w)
        key = {x: cols[x] & mask for x in out}
        last = max(j, key=order.index)
        bill[t] = len({key[x] for x in prev[last] & out} - {0})
        gap = lambda x: len(prev[x] & w)
        early = {key[x] for x in j if gap(x) < gap(last)}
        point, seen = {}, {}
        for y in scan:
            k = key[y]
            if k not in early:
                continue
            def valid(z, x):
                return cols[z] ^ cols[x] in span(cols, fixed | (prev[x] & w))
            if k not in point or not valid(point[k], y):
                assert not (prev[y] & seen.get(k, set()))
                changed += int(k in point)
                point[k] = y
            seen.setdefault(k, set()).add(y)
            assert all(valid(point[k], x) for x in seen[k])
        seeds = set(point.values())
        for y in scan:
            if gap(y) <= gap(last) and cols[y] not in span(cols, fixed | w | seeds):
                seeds.add(y)
        assert len(seeds) == len(j)
        for y in out:
            assert cols[y] in span(cols, fixed | seeds | (w & prev[y]))
    for x in bill:
        for t in subsets(x):
            assert bill[t] <= upper[t] <= upper[x]
    return changed, bill


def split_example():
    # a,b,c,d,e, then u=a+b+d, v=a, y=b, z=c.
    _, bill = check([1, 2, 4, 8, 16, 11, 1, 2, 4], 5,
                    [5, 6, 1, 7, 4, 8, 0, 2, 3], [5, 6, 7, 8])
    assert bill[frozenset(range(5))] == 2
    assert bill[frozenset({0, 1, 2, 4})] == 3


def mixture(n, m, count):
    # Different private groupings. Each group uses a common clock of
    # integer prices, with the binary tree merging one bit per slot.
    h = 4
    block = 2**h
    price = [rng.randrange(h+1) for _ in range(n)]
    plans = []
    for _ in range(count):
        # Sort into classes around different random hidden words. Every
        # member agrees with its class word above its price slot.
        anchors = [rng.randrange(block) for _ in range(m)]
        plans.append([(k, anchors[k] ^ rng.randrange(2**s))
                      for s in price for k in [rng.randrange(m)]])
    k = (n.bit_length()-1)//2
    paths = [(a, {}, F(1,count), True, 0) for a in range(count)]
    spent = F(0)
    probes = skips = 0
    for i, y in enumerate(rng.sample(range(n), n), 1):
        w = F(1, 2**(k-(i.bit_length()-1)//2))
        tau = F(m, 64*n)/w
        total = sum(p[2] for p in paths)
        def test(p):
            c, word = plans[p[0]][y]
            return (word ^ p[1][c]).bit_length() if c in p[1] else h+1
        todo = sorted(paths, key=test, reverse=True)
        paths = []
        def advance(p, yes, skip):
            a, pointer, mass, real, num = p
            c, word = plans[a][y]
            if skip:
                mass *= 2
            elif yes:
                mass *= 1-w/2
            return (a, pointer | {c: word} if yes else pointer, mass,
                    real and (yes == (price[y] < test(p))), num+int(skip))
        lost = F(0)
        while todo:
            mass = 0
            for t, p in enumerate(todo):
                mass += p[2]
                if mass >= total*tau:
                    break
            if mass >= total*tau and price[y] < test(todo[t]):
                probes += 1
                lost += w*mass/total
                paths.extend(advance(p, True, False) for p in todo[:t+1])
                todo = todo[t+1:]
            else:
                a = t if mass >= total*tau else len(todo)
                paths.extend(advance(p, False, False) for p in todo[a:])
                paths.extend(advance(p, b, True) for p in todo[:a] for b in (True, False))
                skips += a
                break
        assert sum(p[2] for p in paths)/total + lost/2 <= 1+3*tau
        spent += lost
    assert probes*F(m, 64*n) <= spent
    assert sorted(p[0] for p in paths if p[3]) == list(range(count))
    for a, pointer, _, real, _ in paths:
        if real:
            assert all((pointer[c] ^ word) < 2**price[y]
                       for y, (c, word) in enumerate(plans[a]))
    return skips


if __name__ == '__main__':
    split_example()
    updates = sum(check([1, 2, *extra], 2, order, scan)[0]
                  for extra in product(range(4), repeat=3)
                  for order in permutations(range(5))
                  for scan in permutations(range(2, 5)))
    for _ in range(400):
        updates += check([1 << i for i in range(5)] + [rng.randrange(32) for _ in range(8)],
                         5, rng.sample(range(13), 13), rng.sample(range(5, 13), 8))[0]
    print('Noninitial replacements:', updates)
    print('Skipped states branched:', sum(mixture(40, 5, 128) for _ in range(8)))
