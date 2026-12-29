"""Check the mixed insertion/peeling drift for every exempt set at each state.
The sorted anchors can be arbitrary. This tests the scheduler separately
from the budgeted pilot and searches checked by check_swing_insert.py.
"""
from collections import Counter
from fractions import Fraction
from random import Random

from check_mixed_peel import greedy, scan, subsets, vamos, witnesses

stats = Counter()


def circuits(rank, pred):
    out = {x:set() for x in pred}
    for i in rank:
        if any(not pred[x] <= i for x in i):
            continue
        front = {x for x in pred if x not in i and pred[x] <= i}
        for t in subsets(front):
            if len(t) < 2 or rank[i|t] != rank[i]+len(t)-1:
                continue
            if all(rank[(i|t)-{x}] == rank[i|t] for x in t):
                for x in t:
                    out[x].add(t)
    return out


def check(order, oracle, rng):
    e = frozenset(order)
    primal = {s: oracle(s) for s in subsets(e)}
    dual = {s:len(s)+primal[e-s]-primal[e] for s in primal}
    answer = scan(primal.__getitem__, frozenset(), order)
    rate = rng.random()**3
    pred = {x:{y for y in order[:i] if rng.random() < rate}
            for i,x in enumerate(order)}

    def close():
        for x in order:
            pred[x].update(set().union(*(pred[y] for y in pred[x])))
        return {x:{y for y in e if x in pred[y]} for x in e}

    lists = [circuits(dual, close()), circuits(primal, pred)]
    anchors = {x for x in e if rng.randrange(5) == 0}
    while True:
        for x in anchors:
            pred[x].update(anchors.intersection(order[:order.index(x)]))
        succ = close()
        live = {x for x in e if primal[e-succ[x]] == primal[e-succ[x]-{x}]
                and primal[frozenset(pred[x])|{x}] > primal[frozenset(pred[x])]}
        m = len(live)
        if not m:
            break
        u = live - anchors
        assert 2*len(u) >= m
        opts = [witnesses(dual, succ), witnesses(primal, pred)]
        choices = {(x,i):min(opts[i][x],key=len) for x in live for i in (0,1)}
        anchor,side = min(choices,key=lambda p:len(choices[p]))
        h = len(choices[anchor,side])
        assert h >= 2
        mass = Counter()
        for x in u:
            mass[x] += Fraction(1,2*len(u))
            for i in (0,1):
                t = choices[x,i]
                assert t <= live and t in lists[i][x] and len(t & anchors) <= 1
                for y in t:
                    mass[y] += Fraction(1,4*len(u)*len(t))
        assert sum(mass.values()) == 1
        for g in primal:
            d = {x:min(max((len(t-g) for t in ls[x]),default=0)
                       for ls in lists) for x in e-g}
            counts = [sum(v >= i for v in d.values()) for i in range(1,len(e)+1)]
            def bank(j):
                return j+sum(min(j,4*c) for c in counts)
            saved = bank(m)-bank(m-1)
            good = sum((mass[y] for y in g & u),Fraction())
            assert bank(m) <= m + 4*sum(d.values())
            if saved < 1 + h//4:
                assert good >= Fraction(1,32)
                stats['probe branch'] += 1
            assert saved/h + good*Fraction(h-1,h) >= Fraction(1,64)
            stats['states with mask'] += 1
        # Move to another refinement, checking the tournament decision
        # or adding a new sorted anchor as after a successful probe.
        if rng.randrange(2):
            t = choices[anchor,side]
            y = (max if side else min)(t,key=order.index)
            assert (y in answer) == (side == 0)
            if side:
                pred[y].update(t-{y})
            else:
                for z in t-{y}:
                    pred[z].add(y)
        else:
            anchors.add(rng.choice(sorted(u)))


def branches(d):
    # Uniform core with a port replaced by m parallel two-edge paths.
    g = m = d*d
    r = g//2
    def rank(core, singles, pairs):
        return singles+pairs+min(r,core+int(pairs > 0))
    # Exhaust sizes and types of additions to any contraction. If the
    # mobile circuit contains >=5 path labels, a proper subset of <=4
    # already has a dependency (at least two path completions).
    for core in range(g+1):
        for singles in range(m+1):
            for pairs in range(m-singles+1):
                old = rank(core,singles,pairs)
                for done in range(min(2,singles)+1):
                    fresh = 2-done
                    if fresh <= m-singles-pairs:
                        assert rank(core,singles-done,pairs+2)-old < done+2*fresh
    i = r-d
    assert 0 <= i <= d*(d-1)
    assert rank(i+d,0,1) == rank(i,0,0)+d+1
    assert rank(i+d-1,0,1) == rank(i+d,1,0) == rank(i+d,0,1)
    # In the dual after contracting the whole core, test one per pair.
    def dual(k):
        return k+rank(0,k,m-k)-rank(0,0,m)
    assert dual(m) == dual(m-1) == m-1
    assert rank(0,m,0) == m and rank(g,m,0) == rank(g,0,m)
    stats['branch sizes'] += 1


if __name__ == '__main__':
    rng = Random(751)
    for i in range(150):
        n = 8 if i%10 == 0 else rng.randrange(4,8)
        cols = [rng.randrange(16) for _ in range(n)]
        oracle = (vamos if i%10 == 0 else (lambda s:min(n//2,len(s)))
                  if i%3 == 0 else lambda s:len(greedy(cols,(),s)))
        check(rng.sample(range(n),n),oracle,rng)
    for d in range(2,7):
        branches(d)
    assert stats['probe branch']
    print(dict(stats))
