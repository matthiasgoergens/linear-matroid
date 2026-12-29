"""Enumerate every compatible order on small rank tables, including repairs
that start from an unrealizable basis. Comparisons are simulated exactly."""
from collections import Counter
from itertools import permutations
from random import Random

from check_drop_merge import bits, subsets, greedy
from check_future_trees import rank

stats = Counter()


def audit(f, pred, start):
    labels = list(pred)
    full = sum(labels)
    r = f[full]
    bases = [b for b in subsets(full) if b.bit_count() == r == f[b]]
    ideals = [a for a in subsets(full) if all(not pred[x] & ~a for x in bits(a))]
    orders = {}
    for pi in permutations(labels):
        if all(sum(pi[:i]) in ideals for i in range(len(pi))):
            orders[pi] = sum(x for x,v in greedy(f, pi).items() if v)

    def exchanges(worlds):
        out = set()
        for pi in worlds:
            for i in range(len(pi)-1):
                q = pi[:i] + pi[i:i+2][::-1] + pi[i+2:]
                if q in worlds and orders[pi] != orders[q]:
                    out.add(pi[i] | pi[i+1])
        return out

    edges = exchanges(orders)
    covers = [a for a in subsets(full) if all(a & e for e in edges)]
    for b in bases:
        assert any(all((b & a).bit_count() <= (c & a).bit_count() for a in ideals)
                   for c in set(orders.values()))
        stats['unrealizable'] += b not in orders.values()
    b0 = bases[start % len(bases)]
    for pi,answer in orders.items():
        stats['runs'] += 1
        def gap(a, b):
            return f[a] - (a & b).bit_count()
        pre = {x:sum(pi[:i]) for i,x in enumerate(pi)}
        budget = min(sum(1+max(gap(pre[x],b0),gap(pre[x]|x,b0)) for x in bits(w)) for w in covers)
        b,worlds = b0,set(orders)
        while True:
            cover = 0
            for e in sorted(exchanges(worlds)):
                if not cover & e:
                    cover |= e
            if not cover:
                break
            stats['rounds'] += 1
            budget -= cover.bit_count()//2
            assert budget >= 0
            # Retain the complete transcript, here encoded by its extensions.
            known = {x:full for x in labels}
            for q in worlds:
                for i,x in enumerate(q):
                    known[x] &= sum(q[:i])
            public = [a for a in ideals if all(not known[x] & ~a for x in bits(a))]
            c = next(v for v in sorted({orders[q] for q in worlds})
                     if all(gap(a,v) <= gap(a,b) for a in public))
            stats['normalizations'] += c != b
            z = known.copy()
            arcs = [(x,y) for x in bits(c) for y in bits(full ^ c) if f[(c ^ x)|y] == r]
            for x,y in arcs:
                z[y] |= x
            for x in labels:
                for y in labels:
                    if z[y] & x:
                        z[y] |= z[x]
            core = cover
            for x,y in arcs:
                if not known[y]&x and not any(z[t]&x for t in bits(z[y])):
                    core |= x | y
            assert core.bit_count() <= 2*cover.bit_count()
            tests = set()
            def extreme(group, latest=False):
                a = (max if latest else min)(group,key=pi.index)
                for x in group-{a}:
                    tests.add((x,a) if latest else (a,x))
                return a
            groups = {}
            for x in bits(c & core):
                y = extreme({x} | {t for s,t in arcs if x == s and t & core})
                groups.setdefault(y,set()).add(x)
            b = c
            for y, group in groups.items():
                b = (b ^ extreme(group,True)) | y
            assert b in bases
            for a in list(pre.values())+[full]:
                assert gap(a,b) <= max(0,gap(a,c)-1)
            new = 0
            for x in bits(cover):
                if c & x:
                    if extreme({x} | {y for y in bits(core & ~c) if z[y]&x}) != x:
                        new |= x
                elif extreme({x} | set(bits(z[x]&core&c)),True) != x:
                    new |= x
            worlds = {q for q in worlds if all(q.index(x)<q.index(y) for x,y in tests)}
            assert all(new & e for e in exchanges(worlds))
            stats["endpoints"] += cover.bit_count()
        assert {orders[q] for q in worlds} == {answer}


if __name__ == '__main__':
    rng = Random(927)
    for i in range(160):
        pred = {}
        for x in bits(31):
            pred[x] = 0
            for y in bits(x-1):
                if rng.randrange(3) == 0:
                    pred[x] |= pred[y] | y
        cols = {x:rng.randrange(8) for x in pred}
        cap = rng.randrange(1,5)
        audit({a:rank(cols[x] for x in bits(a)) if i%2 else min(cap,a.bit_count())
               for a in subsets(31)},pred,i)
    print(dict(stats))
