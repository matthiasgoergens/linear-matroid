"""Screen local supports using a solved delayed order and shared extrema.
Labels are nonnegative integers. All old/true markers share a time axis.
"""
from itertools import combinations
from pooled_rows import plan
from transpose_forest import solve as transpose
from rank_pair import support, table
from rank_sparse import solve, forced
from table_route import build


def screen(rank, rows, cols, basis, first, last, cheap, before, rng, cap=3, *, thin=None):
    """first/last are batched old extrema, cheap batched true minima.
    Optional thin = (denominator, delay rank, graph correction oracle).
    before(x,a) compares true marker x with old marker a (strict).
    """
    assert cap >= 2
    root = max(rows | cols, default=0)+1
    def rk(s):
        return rank(s-{root})
    ids = [root, *rows]
    data = table(rk, basis, ids, last)
    tree, _ = build(data, ids, basis, last, first, rng)
    birth = dict(zip(rows, last([support(rank,basis,b) for b in rows]), strict=True))
    cells = {g: {b for b in rows if birth[b] == g} for g in set(birth.values())}
    dates = {g: {g} for g in cells}
    for u, v, a in tree:
        if a not in cells:
            assert birth[u] == birth[v]
            dates[birth[u]].add(a)
    assert set().union(*dates.values()) == basis

    local = {}
    ignored = {x: set() for x in cols}
    for g, c in cells.items():
        def proj(s):
            return rank(s | (rows-c))-len(rows-c)
        d = dates[g]
        assert len(d) == len(c) == proj(d)
        for x in cols-d:
            local[g, x] = support(proj, d, x)
    pools = {(g,a): {x for x in cols-d if a in local[g,x]}
             for g,d in dates.items() for a in d}
    keep = {g: d & cols for g,d in dates.items()}
    if thin is None:
        for _ in range(cap):
            live = [i for i,s in pools.items() if s]
            for (g,a), x in zip(live, cheap([pools[i] for i in live]), strict=True):
                keep[g].add(x)
                pools[g,a].remove(x)
        for (g,x), s in local.items():
            if x not in keep[g]:
                ignored[x].update(s)
        live = [x for x,s in ignored.items() if s]
        tail = {x for x,a in zip(live, last([ignored[x] for x in live]), strict=True)
                if before(x,a)}
    else:
        q, cost, correct = thin
        assert q >= 1
        for (g,a), xs in pools.items():
            for x in xs:
                if rng.randrange(q) == 0:
                    ignored[x].add(a)
        live = [x for x,s in ignored.items() if s]
        marked = {x for x,a in zip(live,last([ignored[x] for x in live]),strict=True)
                  if before(x,a)}
        k = cost(marked)
        tail = {x for x in cols if cost(marked | {x}) == k}
        for g,a,x in correct({(g,a,x) for (g,a),xs in pools.items() for x in xs-tail}):
            keep[g].add(x)
    forced_late = tail.copy()
    early, late = ({x: set() for x in cols} for _ in range(2))
    for g,c in cells.items():
        d = dates[g]
        copies = {-a-1: a for a in d}
        def proj(s):
            return rk({copies.get(y,y) for y in s} | (rows-c))-len(rows-c)
        def lift(extrema):
            return lambda batch: [-a-1 for a in extrema([{copies[j] for j in s}
                                                         for s in batch])]
        keys = set(copies)
        targets = list(keep[g])
        need = [x for x in targets if x not in tail]
        old = [x for x in targets if x in d]
        for h in range(5):
            jobs = list(set(need+old))
            if not jobs:
                break
            ans = solve(proj, keys, [root,*c], jobs, h, lift(last), lift(first), rng)
            bases = forced(proj, keys, ans, lift(last))
            bad = {x: support(proj,b,x) & keys for x,b in zip(jobs,bases,strict=True)}
            live = [x for x,s in bad.items() if s]
            worst = dict(zip(live, last([{copies[j] for j in bad[x]} for x in live]), strict=True))
            pairs = {x: {x,worst[x]} for x in old if x in worst}
            earlier = dict(zip(pairs, first(list(pairs.values())), strict=True))
            for x,t in zip(jobs,ans,strict=True):
                if x in need and (x not in worst or
                                  (worst[x] != x and not before(x,worst[x]))):
                    early[x].update(t)
                    need.remove(x)
                if x in old and (x not in worst or earlier[x] != x):
                    late[x].update(t)
                    old.remove(x)
        assert not old
        forced_late.update(need)
    return list(cells.values()), early, late, forced_late, tail


def predict(rank, groups, early, late, required, less, rng, *, feasible_cost=None):
    """Minimise 2 rank(delays) + residual excess. Exponential free work."""
    choices = [x for x in early if x not in required and early[x] != late[x]]
    def bill(d):
        return 2*rank(d) + sum(max(0,sum(len(g & (late[x] if x in d else early[x]))
                                         for x in early)-2*len(g)) for g in groups)
    def objective(d):
        if feasible_cost is None:
            return bill(d)
        return (bill(d) != 2*rank(d), feasible_cost(d))
    delay = min((required | set(t) for i in range(len(choices)+1)
                 for t in combinations(choices,i)), key=objective)
    supports = {x: late[x] if x in delay else early[x] for x in early}
    pivots, donors, high = plan(groups,supports)
    picked = set(pivots.values())
    frozen = picked | high
    rows = set().union(*groups) - high - pivots.keys()
    residual = {x: t & rows for x,t in supports.items() if x not in picked}
    residual.update({b: {a} & rows for b,a in donors.items()})
    ans = transpose(lambda s: rank(s | frozen)-len(frozen), rows, residual,
                    lambda a,b: less(delay,a,b), rng)
    return ans | picked, delay, high, bill(delay)
