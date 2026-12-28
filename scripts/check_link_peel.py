"""Exercise the link peeling theorem over prime fields on small ranks."""
from functools import lru_cache
from itertools import combinations
from random import Random


def subsets(s, limit):
    for k in range(limit+1):
        yield from map(frozenset, combinations(s, k))


def check_anchors(B, order, rank, free, witnesses):
    """Every pilot, including empty and full, with strict order fixed."""
    pos = {x: i for i, x in enumerate(order)}
    for r in subsets(B, len(B)):
        c = free(r)
        z = {i: next(iter(free(r | {i}) - c)) for i in B-r}
        reports = c | set(z.values())
        pairs = set()
        support = {x: {j for j in B if rank((B-{j}) | {x}) == len(B)}
                   for x in reports}
        for i, date in z.items():
            earlier = frozenset(order[:pos[date]])
            price = earlier | {date}
            compressed = (earlier & c) | {date}
            assert rank((B-r) | price) == rank((B-r-{i}) | price)
            eligible = {j for j in z if pos[z[j]] >= pos[date]} - {i}
            reach = {i}
            for step in range(4):
                local = {x for x in c | {date} if reach & support[x]}
                reach.update(eligible & set().union(*(support[x] for x in local)))
            restricted = (earlier & local) | {date}
            used = set()
            for d in subsets(eligible, 3):
                frozen = B-d-{i}
                assert rank(frozen | compressed) == rank(frozen | price)
                assert rank(frozen | compressed | {i}) == rank(frozen | price | {i})
                assert (rank(frozen | restricted) < rank(frozen | restricted | {i})) == (
                        rank(frozen | compressed) < rank(frozen | compressed | {i}))
                if rank(frozen | restricted) < rank(frozen | restricted | {i}):
                    assert d
                    if not used.intersection(d):
                        used.update(d)
            pairs.update(frozenset((i, j)) for j in used)
        # Unordered construction. Only compare each nominee to pilot winners.
        cover = set()
        basis = (B-r) | c
        residual = {x: {i for i in B-r if rank((basis-{i}) | {x}) == len(B)}
                    for x in set(z.values())}
        for t in combinations(sorted(B-r), 4):
            j = frozenset(t)
            edges = set(map(frozenset, combinations(j, 2)))
            if edges & cover:
                continue
            repeated = [i for i in j if all(z[a] == z[i] for a in j & residual[z[i]])]
            if not repeated or any(len(j & residual[z[i]]) < 2 for i in j):
                continue
            for i in repeated:
                test = (B-j) | {z[i]} | {x for x in c if pos[x] < pos[z[i]]}
                if rank(test | {i}) == rank(test):
                    break
            else:
                cover.update(edges)
                # Charge only in the analysis, using the true earliest nominee.
                i = min(j, key=lambda a: pos[z[a]])
                assert i in repeated
                full = (B-j) | set(order[:pos[z[i]]+1])
                assert rank(full | {i}) > rank(full)
        # Each J chooses a public nominee, without using the price order.
        # Shared minima are cached by request, comparisons by label pair.
        bridge = set()
        cache = {}
        directions = {}
        for t in combinations(sorted(B-r), 4):
            j = frozenset(t)
            edges = set(map(frozenset, combinations(j, 2)))
            if edges & bridge or any(len(j & residual[z[i]]) < 2 for i in j):
                continue
            pivot = z[t[-1]]
            test = (B-j) | {z[a] for a in j}
            for step in range(4):
                if any(rank(test | {a}) == rank(test) for a in j):
                    break
                outside = frozenset(x for x in c if rank(test | {x}) > rank(test))
                if outside:
                    if outside not in cache:
                        cache[outside] = min(outside, key=pos.get)
                    w = cache[outside]
                    if (w, pivot) not in directions:
                        directions[w, pivot] = pos[w] < pos[pivot]
                    if directions[w, pivot]:
                        test = test | {w}
                        continue
                bridge.update(edges)
                i = min(j, key=lambda a: pos[z[a]])
                full = (B-j) | set(order[:pos[z[i]]+1])
                assert rank(full | {i}) > rank(full)
                break
            else:
                assert rank(test) == len(B)
        for y, j in witnesses:
            if len(j) == 4 and y not in reports:
                if not any(y in free(r | (j-{i})) for i in j):
                    assert j.isdisjoint(r)
                    assert all(pos[z[i]] < pos[y] for i in j)
                    assert all(len(j & residual[z[i]]) >= 2 for i in j)
                    assert any(e <= j for e in cover)
                    assert any(e <= j for e in bridge)
                    first = min(pos[z[i]] for i in j)
                    assert sum(pos[z[i]] == first for i in j) >= 2
            if len(j) >= 2 and j.isdisjoint(r) and y not in reports:
                assert any(e <= j for e in pairs)


def check(cols, p, q, order):
    B = frozenset(range(q))
    E = frozenset(order)

    @lru_cache(None)
    def rank(X):
        pivots = {}
        for x in sorted(X):
            row = cols[x]
            for i in range(q):
                if row[i]:
                    if i not in pivots:
                        pivots[i] = [a * pow(row[i], -1, p) % p for a in row]
                        break
                    row = [(a-row[i]*b) % p for a, b in zip(row, pivots[i])]
        return len(pivots)

    girth = next(len(a) for a in subsets(E, q+1) if rank(a) < len(a))

    @lru_cache(None)
    def free(t):
        s = B-t
        for y in order:
            if rank(s | {y}) > len(s):
                s = s | {y}
        return s-(B-t)

    witnesses = [(y, j) for j in subsets(B, 4) for y in free(j)
                 if all(y not in free(j-{i}) for i in j)]
    check_anchors(B, order, rank, free, witnesses)
    outside = [x for x in order if x not in B]
    for a in range(1, len(outside)+1):
        P = frozenset(outside[:a])
        late = set(order[order.index(outside[a-1])+1:])

        def f(t):
            return rank((B-t) | P) - len(B-t)

        for budget in (0, 1, 3):
            pairs = set()
            core = B
            while True:
                for i in sorted(core):
                    links = [d for d in subsets(core-{i}, 3) if f(d | {i}) == f(d)]
                    cover = next((z for z in subsets(core-{i}, budget)
                                  if all(z & d for d in links)), None)
                    if cover is not None:
                        pairs.update(frozenset((i, j)) for j in cover)
                        core = core-{i}
                        break
                else:
                    break
            assert len(pairs) <= budget*q
            missed = set()
            for y, j in witnesses:
                if y in late and not any(e <= j for e in pairs):
                    assert j <= core
                    missed.add(y)
            assert missed <= free(core)
            assert len(missed) <= len(core)-f(core)
            if f(core) < a:
                assert len(missed) <= q-girth+1


if __name__ == '__main__':
    rng = Random(821)
    for p in (2, 3, 5):
        for _ in range(30):
            q = rng.choice([4, 5, 6])
            cols = [[int(i == j) for i in range(q)] for j in range(q)]
            cols += [rng.choices(range(p), k=q) for _ in range(q)]
            check(cols, p, q, rng.sample(range(2*q), 2*q))
    print("90 inputs over GF(2), GF(3) and GF(5), all pilots, outsider cuts and three budgets passed")
