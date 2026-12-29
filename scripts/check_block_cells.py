"""Enumerate cell marks and optimal cutoffs on small binary examples."""
from collections import Counter
from itertools import product
from random import Random

from check_packet_splice import greedy


def check(rng, n, counts, staircase=False):
    # True positions are label IDs. Public tie order may differ.
    E = set(range(n))
    cols = [rng.randrange(1 << (n // 2)) for _ in range(n)]
    ids = rng.sample(range(n), n)
    pred = []
    for y in range(n):
        pred.append({y}.union(*(pred[x] for x in range(y)
                                if ids[x] < ids[y] and rng.random() < .22)))
    blocks = [sorted(rng.sample(range(n), rng.randint(2, n))) for _ in range(3)]
    inc = [[i for i, row in enumerate(blocks) if x in row] for x in range(n)]
    size = rng.randint(1, 3)
    cell = [v // size for v in rng.sample(range(n), n)]
    chunk = rng.randint(1, 3)
    if staircase:
        cols = [1 << (x//2) for x in range(n)]
        ids = [x ^ 1 for x in range(n)]
        blocks = [list(range(start, n, 2)) for start in (1, 5, 0)]
        inc = [[i for i, row in enumerate(blocks) if x in row] for x in range(n)]
        pred = [{x} for x in range(n)]
        if staircase == 1:
            size = 1
            cell = list(range(n))
        else:
            # Some odd labels have recent predecessors in other cells.
            pred = [{x-2,x} if x%2 and x > 1 else {x} for x in range(n)]
            for y in range(3, n, 2):
                pred[y].update(pred[y-2])
        chunk = 2
    floor = [-1]*n
    for row in blocks:
        for j, x in enumerate(row):
            if j >= chunk:
                floor[x] = max(floor[x], row[j//chunk*chunk-1] + .5)
    if staircase:
        for y in range(0, n, 2):
            floor[y] = y
    elif rng.random() < .5:
        for y in range(n):
            if rng.random() < .5:
                floor[y] = y
    t = [max(floor[z] for z in pred[y]) for y in range(n)]
    G = greedy(cols, range(n))
    W = greedy(cols, sorted(E, key=lambda x: (t[x], ids[x])))
    need = [{cell[z] for z in pred[y] if z > t[y]} for y in range(n)]
    k = max(map(len, need))
    paired = {x: {} for x in W - G}
    for i, row in enumerate(blocks):
        q = []
        for j, y in enumerate(row):
            if y not in paired:
                continue
            for pos, x in q:
                if pos//chunk < j//chunk and cell[x] not in need[y]:
                    assert x < t[y]
                    paired[x][i] = y
                    q.remove((pos, x))
                    break
            q.append((j, y))
            assert len(q) <= chunk + k*size
    full = {x for x in paired if len(paired[x]) == len(inc[x])}
    assert len(paired) - len(full) <= len(blocks)*(chunk + k*size)
    hits = Counter()
    for bits in product((0, 1), repeat=max(cell)+1):
        xs = {x for x in E if not bits[cell[x]]}
        s = [max([t[y], *(pred[y] & xs)]) for y in range(n)]
        order = sorted(E, key=lambda z: (s[z], ids[z]))
        assert all(order.index(x) <= order.index(y) for y in E for x in pred[y])
        V = greedy(cols, order)
        live = {x for x in full & xs if all(bits[c] for y in paired[x].values()
                                            for c in need[y])}
        hits.update(live)
        assert not live & V
        if live:
            for x in live:
                for y in paired[x].values():
                    assert y in V and s[x] < s[y]
                    counts['live pairs'] += 1
                    counts['multiple required cells'] += len(need[y]) > 1
            d = max(1, max(map(len, inc)))
            # A cutoff excludes a suffix in the restriction to its block.
            suffix = []
            for row in blocks:
                local = [z for z in order if z in row]
                suffix.append([set(local[j:]) for j in range(len(local)+1)])
            best = min(len(V ^ (E - set().union(*reject))) for reject in product(*suffix))
            assert len(live) <= d*best
            counts['cutoff families'] += 1
        counts['orders'] += 1
    for x in full:
        forced = set().union(*(need[y] for y in paired[x].values()))
        assert hits[x] == 2**(max(cell)-len(forced))
    counts['inputs'] += 1


if __name__ == '__main__':
    rng = Random(95204)
    totals = Counter()
    for size in range(5, 11):
        for _ in range(50):
            check(rng, size, totals)
    check(rng, 10, totals, staircase=True)
    for _ in range(10):
        check(rng, 10, totals, staircase=2)
    assert totals["multiple required cells"] > 0
    print(totals)
