"""Exhaust overlapping clocks on seeded binary matroids. Label order = weight order."""
from itertools import combinations
from collections import Counter
from random import Random
from check_packet_splice import greedy


def check(rng, n):
    E = range(n)
    cols = [rng.randrange(1 << (n // 2)) for _ in E]
    ids = rng.sample(list(E), n)
    rows = [sorted(rng.sample(list(E), rng.randint(2, n))) for _ in range(4)]
    incident = [[j for j, row in enumerate(rows) if x in row] for x in E]
    pred = []
    for x in E:
        pred.append({x}.union(*(pred[y] for y in range(x)
                                if ids[y] < ids[x] and rng.random() < .25)))
    U = [{z for y in pred[x] for z in [y] + [a for j in incident[y]
          for a in rows[j] if a <= y]} for x in E]
    samples = [frozenset(c) for k in E for c in combinations(E, k)] + [frozenset(E)]
    data = {}
    for C in samples:
        t = [max(C & u, default=-1) for u in U]
        W = greedy(cols, sorted(E, key=lambda x: (t[x], ids[x])))
        end = [max((t[y] for y in row if y in W), default=-1) for row in rows]
        X = {x for x in E if x not in W and all(end[j] > t[x] for j in incident[x])}
        T = {x for x in W if any(end[j] <= x for j in incident[x])}
        for j, row in enumerate(rows):
            late = [x for x in row if x in W and x >= end[j]]
            if late:
                assert not any(late[0] < a <= late[-1] for a in C if a in row)
        data[C] = t, W, X, T
    stats = Counter(inputs=1)
    G = data[samples[-1]][1]
    drops = {}
    for C, (t, W, X, T) in data.items():
        for stride in (1, 2, 4):
            recent = [{a for a in pred[y] if a > t[y]} for y in E]
            good = {y for y in E if len(recent[y]) < stride}
            guards = {max(W & good & set(row), key=t.__getitem__)
                      for row in rows if W & good & set(row)}
            paid = set().union(*(recent[y] for y in guards))
            assert len(paid) <= len(rows)*(stride-1)
            s = [max([t[y], *(pred[y] - paid)]) for y in E]
            assert all(s[x] == x for x in set(E) - paid)
            assert all(s[y] == t[y] for y in guards)
            assert all(s[x] <= s[y] for y in E for x in pred[y])
            V = greedy(cols, sorted(E, key=lambda x: (s[x], ids[x])))
            assert guards <= V
            missing = W - G - paid
            for row in rows:
                last = max((t[y] for y in W & good & set(row)), default=-1)
                stretch = [x for x in row if x in W & good and last <= x]
                if stretch:
                    assert not any(stretch[0] < a <= stretch[-1] for a in C if a in row)
                missing.difference_update(stretch)
            for x in missing & good:
                assert x not in V
                assert all(any(y in guards and s[y] > x for y in rows[j])
                           for j in incident[x])
                stats['joint exposures'] += 1
            stats['guard orders'] += 1
        drops[C] = set()
        assert W & C <= G
        for x in C:
            new, V, _, _ = data[C - {x}]
            movers = {y for y in E if t[y] == x}
            cut = (new[x], ids[x])
            L = {y for y in movers if (new[y], ids[y]) < cut}
            A = {y for y in W if (t[y], ids[y]) < cut}
            def gain(S):
                return len(greedy(cols, A | S)) - len(A)
            assert (gain(L | {x}) > gain(L)) == (x in V)
            stats['rank tests'] += 1
            if x in V - W:
                drops[C].add(x)
                assert x in X or x in data[C - {x}][3]
    for D in (2, 3, 5):
        cost = bill = exact = 0
        for C, (t, W, X, T) in data.items():
            weight = (D - 1)**(n - len(C))
            exact += weight * (D - 1) * len(drops[C])
            cost += weight * len(W - G)
            bill += weight * (len(T) + (D - 1) * len(X & C))
        assert cost <= exact <= bill
    for F, (f, A, _, _) in data.items():
        for C, (t, W, X, T) in data.items():
            if not C <= F:
                continue
            stats['nested samples'] += 1
            for x in W - A:
                assert f[x] > t[x]
                R = C | {f[x]}
                s, V, bad, _ = data[R]
                assert x not in V
                assert all(y in V and s[y] == t[y] for y in W if t[y] > f[x])
                assert x in T or x in bad
                stats['promotions'] += 1
                stats['required exposure'] += x not in T
    return stats


if __name__ == '__main__':
    rng = Random(32491)
    counts = Counter()
    for size in range(3, 9):
        for _ in range(35):
            counts.update(check(rng, size))
    print(counts)
