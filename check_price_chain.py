"""Small-instance checks of PRICE_CHAIN.md. Only ask() drives searches."""
from bisect import bisect_right
from itertools import permutations, combinations
from math import comb
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy


def menu(n, rank):
    # Exhaust orders to collect the smaller menu of actually attained prices.
    ground = set(range(n))
    seen, prices = {}, {}
    for order in permutations(range(n)):
        r = {x: j for j, x in enumerate(order, 1)}
        B = scan(rank, set(), order)
        adj = {y: [x for x in B if rank((B-{x}) | {y}) == len(B)]
               for y in sorted(ground - B)}
        a = {y: max(v, key=r.get) for y, v in adj.items() if v}
        W = set(a.values())
        counts = tuple(list(a.values()).count(x) for x in range(n))
        assert seen.setdefault((frozenset(B), counts), a) == a
        for x in sorted(W, key=r.get):
            ready = {u for u in W if all(
                v == u or v not in W for y in a if a[y] == u for v in adj[y])}
            assert x in ready
            copies = {z: next(y for y in a if a[y] == z) for z in ready}
            for z, y in copies.items():
                assert set(adj[y]) & ready == {z}
                assert rank((B-ready) | {z, y}) == len(B-ready)+1
            W.remove(x)
        p = [0]*n
        for y, x in a.items():
            p[y] = r[x]
        for x in B:
            p[x] = min((p[y] for y in a if x in adj[y]), default=n)
        edges = [(x, y) for y in adj for x in adj[y]]
        assert all(r[x] <= p[x] <= p[y] < r[y] for x, y in edges)
        prices[order] = tuple(p), edges
    return prices


def solve(order, prices, arrival, b, audit=None):
    n, F = len(order), 2**b
    L = sorted({p for p, _ in prices.values()})
    truth, edges = prices[order]
    pos = {x: j for j, x in enumerate(order, 1)}
    known = set()
    calls = 0

    def ask(u, v):
        nonlocal calls
        calls += 1
        if pos[u] < pos[v]:
            known.add((u, v))
            return True
        known.add((v, u))
        return False

    C = []
    cat = [comb(2*i, i)//(i+1) for i in range(n+1)]
    assert cat[n] <= 4**n
    records = {(p, ()): cat[n] for p in L}
    d = 0
    bad = set()
    for step, x in enumerate(arrival, 1):
        pre = tuple(pos[c] for c in C)
        W = sum(records.values())
        hist = [0]*(len(C)+1)
        for (p, ranks), w in records.items():
            hist[bisect_right(ranks, p[x])] += w
        marks, mass = [], 0
        for i, w in enumerate(hist):
            mass += w
            if F*mass > W:
                marks.append(i)
                mass = 0
        assert len(marks) < F
        lo, hi = -1, len(marks)
        while hi-lo > 1:
            z = (lo+hi)//2
            i = marks[z]
            if i and ask(x, C[i-1]):
                hi = z
            elif i < len(C) and ask(C[i], x):
                lo = z
            else:
                lo = hi = z
        if lo == hi:
            # Group tree records by ranks. All shapes in a gap have equal mass.
            i = marks[lo]
            new = {}
            for (p, ranks), w in records.items():
                ends = (0,)+ranks+(n+1,)
                g = ends[i+1]-ends[i]-1
                if p == truth and ranks == pre:
                    assert g >= 1
                assert not g or w % cat[g] == 0
                for r in range(ends[i]+1, ends[i+1]):
                    copies = cat[r-ends[i]-1]*cat[ends[i+1]-r-1]
                    new[p, ranks[:i]+(r,)+ranks[i:]] = w//cat[g]*copies
            assert sum(new.values()) <= W
            records = new
            C.insert(i, x)
        else:
            left = marks[lo] if lo >= 0 else -1
            right = marks[hi] if hi < len(marks) else len(C)+1
            for p, ranks in records:
                if left < bisect_right(ranks, p[x]) < right:
                    records[p, ranks] *= F
            if bisect_right(pre, truth[x]) == bisect_right(pre, pos[x]):
                bad.add(x)
                d += 1
        actual = tuple(pos[c] for c in C)
        assert records[truth, actual] >= F**d
        assert sum(records.values()) <= len(L)*2**step*cat[n]
    assert F**d <= cat[n]*len(L)*2**n

    rows = {(p, ranks): 1 for p in L
            for ranks in combinations(range(1, n+1), len(C))}
    R, initial = 0, len(rows)
    for x in sorted(set(order)-set(C)):
        for offset in [-1, 0]:
            targets = {a: bisect_right(a[1], a[0][x])+offset for a in rows}
            live = {a for a in rows if 0 <= targets[a] < len(C)}
            W = sum(rows.values())
            for _ in range(b):
                if not live:
                    break
                mass = sum(rows[a] for a in live)
                for a in sorted(live, key=targets.get):
                    mass -= 2*rows[a]
                    if mass <= 0:
                        pivot = targets[a]
                        break
                if ask(x, C[pivot]):
                    live = {a for a in live if targets[a] < pivot}
                else:
                    live = {a for a in live if targets[a] > pivot}
            if (truth, actual) in live:
                R += 1
                bad.add(x)
            for a in live:
                rows[a] *= F
            assert sum(rows.values()) <= 2*W
    assert F**R <= initial*2**(2*n)
    for x in order:
        known |= {(u, v) for u, y in known if y == x for z, v in known if z == x}
    assert all(x in bad or y in bad or (x, y) in known for x, y in edges)
    assert calls <= (4*b+2)*n
    if audit is not None:
        audit(known, bad)
    return d, R


if __name__ == '__main__':
    rng = Random(343)
    for columns, n in [([1, 1, 2, 3, 0], 5), ([1, 2, 4, 3, 5, 7], 6), (None, 8)]:
        rank = vamos if columns is None else lambda s: len(greedy(columns, (), s))
        table = menu(n, rank)
        cases = rng.sample(list(table), min(120, len(table)))
        results = [solve(order, table, rng.sample(range(n), n), b)
                   for order in cases for b in (1, 2, 5)]
        print(n, 'labels,', len(table), 'orders,', len(results),
              'searches, nonzero D and R counts:', sum(d>0 for d,r in results),
              sum(r>0 for d,r in results))
