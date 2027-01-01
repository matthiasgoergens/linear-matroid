"""Exhaust compatible orders for small binary instances of packet replay.

Use full source orders in place of the grouped solver. The public order
records chunk boundaries and source comparisons, not the hidden order.
"""
from itertools import permutations
from random import Random

rng = Random(41621)
n = 7
ground = set(range(n))
orders = list(permutations(range(n)))


def greedy(p, columns):
    span, wins = {0}, set()
    for x in p:
        v = columns[x]
        if v not in span:
            wins.add(x)
            span |= {v ^ a for a in span}
    return wins


def defect(p, wins, packets):
    out = 0
    for group in packets:
        a = [x in wins for x in p if x in group]
        out += min(a[:j].count(False) + sum(a[j:]) for j in range(len(a)+1))
    return out


def simulate(columns, packets, truth):
    optimum = {p: greedy(p, columns) for p in orders}
    e = max(defect(p, win, packets) for p, win in optimum.items())
    allowed = orders
    yes, no = set(), set()
    seen = [0, 0, 0, 0]
    for stage in range(5):
        active = ground - yes - no
        if not active:
            break
        seen[0] += 1
        marks = []
        for rev in [False, True]:
            # Use the most recent transcript even on the dual pass.
            p = truth[::-1] if rev else truth
            ext = [q[::-1] if rev else q for q in allowed]
            pred = {x: set.intersection(*(set(q[:q.index(x)]) for q in ext))
                    for x in ground}
            times = dict.fromkeys(ground, -1)
            cuts, sources, pairs = [], [], []
            f = 0
            for group in packets:
                seq = [x for x in p if x in active & group]
                size = (len(seq) + 2)//3
                if not size:
                    continue
                f += size
                chunks = [seq[i:i+size] for i in range(0, len(seq), size)]
                for a, b in zip(chunks, chunks[1:]):
                    cuts.extend((x, a[-1]) for x in a[:-1])
                    cuts.extend((a[-1], x) for x in b)
                    sources.append(a[-1])
                    pairs.append((a, b))
                    for x in b:
                        times[x] = p.index(a[-1])
            sources.sort(key=p.index)
            cuts.extend(zip(sources, sources[1:]))
            base = ext[0]
            proxy = tuple(sorted(base, key=lambda x: max(times[z] for z in pred[x] | {x})))
            q = proxy[::-1] if rev else proxy
            assert q in allowed
            W = optimum[q]
            assert len(yes - W) + len(no & W) <= stage * 4*e + rev * 2*e
            if rev:
                W = ground - W
            mark = set()
            for a, b in pairs:
                mark.update(a[:len(W.intersection(b))])
            assert len(mark) + f >= len(active & W)
            allowed = [q[::-1] if rev else q for q in ext
                       if all(q.index(x) < q.index(y) for x, y in cuts)]
            assert truth in allowed
            for q in allowed:
                err = len(mark & optimum[q] if rev else mark - optimum[q])
                assert err <= 2*e
            marks.append(mark)
        a, b = marks
        seen[1] += len(a & b)
        yes.update(a)
        no.update(b - a)
        seen[2] += len(allowed)
        seen[3] += len(yes - optimum[truth]) + len(no & optimum[truth])
        for q in allowed:
            assert len(yes - optimum[q]) + len(no & optimum[q]) <= (stage+1)*4*e
        if not a and not b:
            break
    return seen


if __name__ == '__main__':
    totals = [0]*4
    for i in range(80):
        columns = [rng.randrange(1, 8) for _ in ground]
        if i % 4 == 0:
            columns = [1 << (x % 3) for x in ground]
        packets = [set(range(j, n, 1 + i%3)) for j in range(1 + i%3)]
        counts = simulate(columns, packets, rng.choice(orders))
        totals = [a+b for a,b in zip(totals, counts)]
    print("phases, conflicting marks, compatible orders checked, cumulative errors:", totals)
    assert all(totals)
